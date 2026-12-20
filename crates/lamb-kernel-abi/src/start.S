# Freestanding Linux x86-64 entry for the verification image. Read one .lkir
# from stdin, send the fixed-width C result to stdout and exit with ABI status.
# One extra byte distinguishes a full buffer from an oversized request.
.section .bss
.balign 16
input:  .skip 65537
.balign 16
arena:  .skip 65536 * 4
out:    .skip 32

.section .text
.globl _start
.type _start,@function
_start:
    xor %ebp, %ebp
    xor %r12d, %r12d
.Lread:
    xor %eax, %eax
    xor %edi, %edi
    lea input(%rip), %rsi
    add %r12, %rsi
    mov $65537, %edx
    sub %r12, %rdx
    syscall
    cmp $-4, %rax
    je .Lread
    test %rax, %rax
    js .Lerror
    jz .Lcheck
    add %rax, %r12
    cmp $65536, %r12
    jbe .Lread
    jmp .Lerror
.Lcheck:
    lea input(%rip), %rdi
    mov %r12, %rsi
    lea arena(%rip), %rdx
    mov $65536, %ecx
    mov $4, %r8d
    lea out(%rip), %r9
    call lamb_check_lkir_abi
    mov %eax, %r12d
    mov $32, %edx
    lea out(%rip), %rsi
.Lwrite:
    mov $1, %eax
    mov $1, %edi
    syscall
    cmp $-4, %rax
    je .Lwrite
    test %rax, %rax
    jle .Lerror
    add %rax, %rsi
    sub %rax, %rdx
    jnz .Lwrite
    mov %r12d, %edi
    jmp .Lexit
.Lerror:
    mov $3, %edi
.Lexit:
    mov $60, %eax
    syscall
    ud2
.size _start, .-_start
.section .note.GNU-stack,"",@progbits
