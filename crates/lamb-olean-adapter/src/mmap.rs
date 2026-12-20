//! Minimal isolated read-only POSIX `mmap`/`munmap` wrapper for `.olean` files.
//!
//! Strictly outside `lamb-kernel-core` TCB. Zero external crate dependencies.

use std::fs::{self, File};
use std::os::unix::io::AsRawFd;
use std::path::Path;

use crate::OleanError;

const PROT_READ: i32 = 1;
const MAP_PRIVATE: i32 = 2;

extern "C" {
    fn mmap(
        addr: *mut u8,
        length: usize,
        prot: i32,
        flags: i32,
        fd: i32,
        offset: i64,
    ) -> *mut u8;
    fn munmap(addr: *mut u8, length: usize) -> i32;
}

/// Safe RAII read-only memory-mapped file exposing `&[u8]`.
pub struct MmapFile {
    ptr: *mut u8,
    len: usize,
}

// Read-only immutable mapping can safely be shared/sent across threads.
unsafe impl Send for MmapFile {}
unsafe impl Sync for MmapFile {}

impl MmapFile {
    /// Open and read-only `mmap` a regular file on disk.
    /// Rejects non-regular files (directories/FIFOs) and empty files.
    pub fn open_readonly(path: &Path) -> Result<Self, OleanError> {
        let meta = fs::metadata(path)
            .map_err(|e| OleanError::Io(format!("stat '{}': {}", path.display(), e)))?;
        if !meta.is_file() {
            return Err(OleanError::Io(format!(
                "not a regular file: '{}'",
                path.display()
            )));
        }
        let len_u64 = meta.len();
        if len_u64 == 0 {
            return Err(OleanError::Format(format!(
                "empty .olean file: '{}'",
                path.display()
            )));
        }
        let len = usize::try_from(len_u64)
            .map_err(|_| OleanError::Format(format!("file too large: '{}'", path.display())))?;
        let file = File::open(path)
            .map_err(|e| OleanError::Io(format!("open '{}': {}", path.display(), e)))?;
        let fd = file.as_raw_fd();

        // SAFETY: `fd` is a valid open read-only file descriptor, `len > 0`,
        // `PROT_READ | MAP_PRIVATE` creates a private read-only mapping.
        // The kernel holds the mapping independent of closing `file`.
        let ptr = unsafe { mmap(core::ptr::null_mut(), len, PROT_READ, MAP_PRIVATE, fd, 0) };
        let map_failed = usize::MAX as *mut u8;
        if ptr.is_null() || ptr == map_failed {
            return Err(OleanError::Io(format!(
                "mmap failed for '{}': {}",
                path.display(),
                std::io::Error::last_os_error()
            )));
        }
        Ok(Self { ptr, len })
    }

    #[inline]
    pub fn as_bytes(&self) -> &[u8] {
        // SAFETY: `ptr` is a valid non-null read-only mapping of `len` bytes
        // for the entire lifetime of `&self`.
        unsafe { core::slice::from_raw_parts(self.ptr, self.len) }
    }
}

impl Drop for MmapFile {
    fn drop(&mut self) {
        if !self.ptr.is_null() && self.len > 0 {
            // SAFETY: `ptr` and `len` came directly from `mmap` in `open_readonly`.
            unsafe {
                let _ = munmap(self.ptr, self.len);
            }
        }
    }
}

/// Backing storage for a compacted region: either a zero-copy read-only `mmap`
/// or an owned byte buffer (for synthetic/adversarial unit tests).
pub enum Backing {
    Mmap(MmapFile),
    Owned(Vec<u8>),
}

impl Backing {
    #[inline]
    pub fn as_bytes(&self) -> &[u8] {
        match self {
            Backing::Mmap(m) => m.as_bytes(),
            Backing::Owned(v) => v.as_slice(),
        }
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.as_bytes().len()
    }
}
