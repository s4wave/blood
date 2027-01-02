.intel_syntax noprefix
.text
.globl __chkstk
.globl ___chkstk_ms
__chkstk:
___chkstk_ms:
  sub rsp, 16
  mov [rsp], r10
  mov [rsp+8], r11
  xor r11, r11
  lea r10, [rsp+24]
  sub r10, rax
  cmovb r10, r11
  mov r11, gs:[16]
  cmp r10, r11
  jae 2f
  and r10w, 0xf000
1:
  lea r11, [r11-4096]
  mov byte ptr [r11], 0
  cmp r10, r11
  jne 1b
2:
  mov r10, [rsp]
  mov r11, [rsp+8]
  add rsp, 16
  ret
