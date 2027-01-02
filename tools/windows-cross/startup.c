typedef void (*void_function)(void);
typedef int (*int_function)(void);

typedef struct {
  char *data_start;
  char *data_end;
  unsigned int *index;
  void **callbacks;
  unsigned int zero_fill;
  unsigned int characteristics;
} tls_directory;

extern int main(int, char **, char **);
__declspec(dllimport) int _configure_narrow_argv(int);
__declspec(dllimport) int _initialize_narrow_environment(void);
__declspec(dllimport) int *__p___argc(void);
__declspec(dllimport) char ***__p___argv(void);
__declspec(dllimport) char **_get_initial_narrow_environment(void);
__declspec(dllimport) void _set_app_type(int);
__declspec(dllimport) void exit(int);

#pragma section(".CRT$XIA", long, read)
#pragma section(".CRT$XIZ", long, read)
#pragma section(".CRT$XCA", long, read)
#pragma section(".CRT$XCZ", long, read)
#pragma section(".CRT$XLA", long, read)
#pragma section(".CRT$XLZ", long, read)
#pragma section(".rdata$T", long, read)
#pragma section(".tls", long, read, write)
#pragma section(".tls$ZZZ", long, read, write)

__declspec(allocate(".CRT$XIA")) int_function c_initializers_start[] = {0};
__declspec(allocate(".CRT$XIZ")) int_function c_initializers_end[] = {0};
__declspec(allocate(".CRT$XCA")) void_function initializers_start[] = {0};
__declspec(allocate(".CRT$XCZ")) void_function initializers_end[] = {0};
__declspec(allocate(".CRT$XLA")) void *tls_callbacks_start = 0;
__declspec(allocate(".CRT$XLZ")) void *tls_callbacks_end = 0;
__declspec(allocate(".tls")) char _tls_start = 0;
__declspec(allocate(".tls$ZZZ")) char _tls_end = 0;

int _fltused = 0x9875;
unsigned int _tls_index = 0;

extern const tls_directory _tls_used;
__declspec(allocate(".rdata$T")) const tls_directory _tls_used = {
    &_tls_start, &_tls_end, &_tls_index, &tls_callbacks_start + 1, 0, 0};

void mainCRTStartup(void) {
  _set_app_type(1);
  _configure_narrow_argv(1);
  _initialize_narrow_environment();

  for (volatile int_function *step = c_initializers_start;
       step < c_initializers_end; step++)
    if (*step) (*step)();
  for (volatile void_function *step = initializers_start;
       step < initializers_end; step++)
    if (*step) (*step)();

  exit(main(*__p___argc(), *__p___argv(), _get_initial_narrow_environment()));
}
