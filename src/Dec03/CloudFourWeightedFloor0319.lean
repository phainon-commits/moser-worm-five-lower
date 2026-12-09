import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0319
def c21280 : Cut := ⟨21280,[(0,4716158501352293),(127336279536511924,128220559255515479),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(8610882487532388,8879972565267775),(-2719696793371279,0),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]⟩
def f21280 : AnnotatedLeaf := [⟨⟨22645215963241629,[7, 0, 8, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨12090734656248128,[7, 0, 9, 2, 10, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨37321643418438177,[7, 0, 8, 3, 1, 11, 6, 4]⟩,.terminal⟩]
def t21280 : CornerProof.Search := .done
def c21285 : Cut := ⟨21285,[(0,4716158501352293),(127336279536511924,129104838974519034),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(8610882487532388,9687242798473936),(-2719696793371279,0),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]⟩
def f21285 : AnnotatedLeaf := [⟨⟨22645215963241629,[7, 0, 8, 10, 1, 11, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨12090734656248128,[7, 0, 9, 2, 10, 1, 11, 6, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨37321643418438177,[7, 0, 8, 3, 1, 11, 6, 4]⟩,.terminal⟩]
def t21285 : CornerProof.Search := .done
def c21288 : Cut := ⟨21288,[(0,9432317002704587),(127336279536511924,129104838974519034),(7074237752028440,14148475504056880),(0,1359848396685639),(8610882487532388,9149062643003162),(-2719696793371279,0),(4844420517954849,8610882487532388),(0,2719696793371278),(0,4305441243766194)]⟩
def f21288 : AnnotatedLeaf := [⟨⟨10943929832568785,[4, 0, 9, 8, 5, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6251890445474665,[4, 7, 0, 9, 8, 1, 11]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨54861773759884485,[0, 9, 8, 5, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩]
def t21288 : CornerProof.Search := .done
def c21309 : Cut := ⟨21309,[(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(5439393586742556,6119317785085375),(6458161865649291,8610882487532388),(-679924198342820,0),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f21309 : AnnotatedLeaf := [⟨⟨24513055373886304,[12, 0, 2, 10, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨15907894187262933,[0, 8, 2, 5, 1, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨31636644476778698,[12, 0, 8, 3, 1, 4, 7]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t21309 : CornerProof.Search := .done
def c21322 : Cut := ⟨21322,[(16506554754733027,18864634005409174),(159170349420639905,162707468296654125),(0,7074237752028440),(0,5439393586742556),(4305441243766194,6458161865649291),(-5439393586742557,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]⟩
def f21322 : AnnotatedLeaf := [⟨⟨24091672868188448,[0, 8, 10, 1, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15339203837670183,[0, 2, 10, 1, 6, 7]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨32626717332069303,[0, 2, 10, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t21322 : CornerProof.Search := .done
def c21323 : Cut := ⟨21323,[(16506554754733027,18864634005409174),(159170349420639905,162707468296654125),(0,7074237752028440),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(-5439393586742557,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]⟩
def f21323 : AnnotatedLeaf := [⟨⟨24091672868188448,[0, 8, 10, 1, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15339203837670183,[0, 2, 10, 1, 6, 7]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨32626717332069303,[0, 2, 10, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t21323 : CornerProof.Search := .done
def c21331 : Cut := ⟨21331,[(0,2358079250676146),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,0),(4305441243766194,5381801554707742)]⟩
def f21331 : AnnotatedLeaf := [⟨⟨34571913777933511,[0, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨14376251356728976,[0, 8, 3, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨23109428903265448,[0, 8, 3, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩]
def t21331 : CornerProof.Search := .done
def c21332 : Cut := ⟨21332,[(0,2358079250676146),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,4843621399236968)]⟩
def f21332 : AnnotatedLeaf := [⟨⟨34571913777933511,[0, 2, 3, 1, 11, 6, 4, 7, 12]⟩,.terminal⟩,⟨⟨14376251356728976,[0, 8, 3, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨23109428903265448,[0, 8, 3, 1, 11, 6, 4, 12]⟩,(.rotate 7 .terminal)⟩]
def t21332 : CornerProof.Search := .done
def c21333 : Cut := ⟨21333,[(0,2358079250676146),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(4305441243766194,4843621399236968)]⟩
def f21333 : AnnotatedLeaf := [⟨⟨34571913777933511,[0, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨14376251356728976,[0, 8, 3, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨23109428903265448,[0, 8, 3, 1, 11, 6, 4, 12]⟩,(.rotate 7 .terminal)⟩]
def t21333 : CornerProof.Search := .done
def c21335 : Cut := ⟨21335,[(0,2358079250676146),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,0),(4305441243766194,5381801554707742)]⟩
def f21335 : AnnotatedLeaf := [⟨⟨34571913777933511,[0, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨14376251356728976,[0, 8, 3, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨23109428903265448,[0, 8, 3, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩]
def t21335 : CornerProof.Search := .done
def c21341 : Cut := ⟨21341,[(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(0,5439393586742556),(8610882487532388,10763603109415485),(-2719696793371279,0),(1076360310941548,2152720621883097)]⟩
def f21341 : AnnotatedLeaf := [⟨⟨2673015650168093,[0, 9, 8, 5, 10, 1, 6, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨14931047071012425,[0, 9, 5, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨54453531316747416,[0, 9, 8, 10, 1, 6, 4, 7]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩]
def t21341 : CornerProof.Search := .done
def c21356 : Cut := ⟨21356,[(61310060517579817,62489100142917890),(206921454246831877,208690013684838987),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-8078496483198204,-7534522176590841),(6799241983428195,8159090380113834),(-9687242798473938,-8685279071072787),(2719696793371278,3059658892542687),(-2152720621883098,-1883630544147711)]⟩
def f21356 : AnnotatedLeaf := [⟨⟨13104063523553722,[0, 2, 10, 1, 6, 12]⟩,.terminal⟩,⟨⟨3189168735890195,[2, 3, 1, 6, 12, 0]⟩,(.rotate 3 .terminal)⟩,⟨⟨55764361778484017,[0, 9, 7, 8, 10, 1, 6, 12]⟩,(.rotate 6 .terminal)⟩]
def t21356 : CornerProof.Search := .done
def c21360 : Cut := ⟨21360,[(61310060517579817,62489100142917890),(210458573122846097,212227132560853208),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,3059658892542687),(-2152720621883098,-1883630544147711)]⟩
def f21360 : AnnotatedLeaf := [⟨⟨26496070273746915,[0, 7, 2, 8, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨28082360128071104,[0, 9, 2, 8, 10, 3, 1, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨17479163636109915,[0, 7, 2, 10, 1, 11, 6, 12]⟩,(.rotate 3 .terminal)⟩]
def t21360 : CornerProof.Search := .done
def c21413 : Cut := ⟨21413,[(0,4716158501352293),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(0,5439393586742556),(4305441243766194,6458161865649291)]⟩
def f21413 : AnnotatedLeaf := [⟨⟨41723271029836275,[0, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨12438970993834925,[0, 8, 5, 1, 11, 4, 7]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨17895352014256735,[0, 8, 5, 1, 11, 6, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩]
def t21413 : CornerProof.Search := .done
def c21415 : Cut := ⟨21415,[(0,4716158501352293),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(8610882487532388,11001717428913819),(10878787173485113,16318180760227669),(8610882487532388,16025069923231770),(8159090380113834,9518938776799473),(4305441243766194,5381801554707742)]⟩
def f21415 : AnnotatedLeaf := [⟨⟨29192715914843054,[0, 2, 1, 10, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12406390657093834,[0, 2, 5, 3, 11, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨30458487465991046,[0, 8, 5, 1, 10, 11, 6, 4]⟩,(.cut 1 6 true (.side 5 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t21415 : CornerProof.Search := .done
def c21418 : Cut := ⟨21418,[(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(0,5439393586742556),(4305441243766194,6458161865649291)]⟩
def f21418 : AnnotatedLeaf := [⟨⟨41723271029836275,[0, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨12438970993834925,[0, 8, 5, 1, 11, 4, 7]⟩,(.rotate 4 .terminal)⟩,⟨⟨17895352014256735,[0, 8, 5, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩]
def t21418 : CornerProof.Search := .done
def c21419 : Cut := ⟨21419,[(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(0,5439393586742556),(4305441243766194,6458161865649291)]⟩
def f21419 : AnnotatedLeaf := [⟨⟨41723271029836275,[0, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨12438970993834925,[0, 8, 5, 1, 11, 4, 7]⟩,(.rotate 4 .terminal)⟩,⟨⟨17895352014256735,[0, 8, 5, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩]
def t21419 : CornerProof.Search := .done
def c21441 : Cut := ⟨21441,[(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(7074237752028440,8842797190035550),(10878787173485113,12238635570170752),(5381801554707742,6458161865649291),(4079545190056917,6799241983428195),(4305441243766194,8610882487532388),(0,1359848396685639),(0,1076360310941548)]⟩
def f21441 : AnnotatedLeaf := [⟨⟨22430056382957613,[0, 9, 8, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩,⟨⟨23742976442863720,[0, 9, 8, 5, 10, 1, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨25884561212106602,[0, 9, 2, 3, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t21441 : CornerProof.Search := .done
def cuts : List Cut := [c21280,c21285,c21288,c21309,c21322,c21323,c21331,c21332,c21333,c21335,c21341,c21356,c21360,c21413,c21415,c21418,c21419,c21441]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f21280,t21280,c21280.box),(f21285,t21285,c21285.box),(f21288,t21288,c21288.box),(f21309,t21309,c21309.box),(f21322,t21322,c21322.box),(f21323,t21323,c21323.box),(f21331,t21331,c21331.box),(f21332,t21332,c21332.box),(f21333,t21333,c21333.box),(f21335,t21335,c21335.box),(f21341,t21341,c21341.box),(f21356,t21356,c21356.box),(f21360,t21360,c21360.box),(f21413,t21413,c21413.box),(f21415,t21415,c21415.box),(f21418,t21418,c21418.box),(f21419,t21419,c21419.box),(f21441,t21441,c21441.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check21280 : FifthStrict.CornerKernel.rawCheck f21280 t21280 c21280.box = true := check_of_batch batchCheckOK 0 rfl
theorem area21280 : StrictCut c21280 := physical c21280 f21280 t21280 check21280
theorem check21285 : FifthStrict.CornerKernel.rawCheck f21285 t21285 c21285.box = true := check_of_batch batchCheckOK 1 rfl
theorem area21285 : StrictCut c21285 := physical c21285 f21285 t21285 check21285
theorem check21288 : FifthStrict.CornerKernel.rawCheck f21288 t21288 c21288.box = true := check_of_batch batchCheckOK 2 rfl
theorem area21288 : StrictCut c21288 := physical c21288 f21288 t21288 check21288
theorem check21309 : FifthStrict.CornerKernel.rawCheck f21309 t21309 c21309.box = true := check_of_batch batchCheckOK 3 rfl
theorem area21309 : StrictCut c21309 := physical c21309 f21309 t21309 check21309
theorem check21322 : FifthStrict.CornerKernel.rawCheck f21322 t21322 c21322.box = true := check_of_batch batchCheckOK 4 rfl
theorem area21322 : StrictCut c21322 := physical c21322 f21322 t21322 check21322
theorem check21323 : FifthStrict.CornerKernel.rawCheck f21323 t21323 c21323.box = true := check_of_batch batchCheckOK 5 rfl
theorem area21323 : StrictCut c21323 := physical c21323 f21323 t21323 check21323
theorem check21331 : FifthStrict.CornerKernel.rawCheck f21331 t21331 c21331.box = true := check_of_batch batchCheckOK 6 rfl
theorem area21331 : StrictCut c21331 := physical c21331 f21331 t21331 check21331
theorem check21332 : FifthStrict.CornerKernel.rawCheck f21332 t21332 c21332.box = true := check_of_batch batchCheckOK 7 rfl
theorem area21332 : StrictCut c21332 := physical c21332 f21332 t21332 check21332
theorem check21333 : FifthStrict.CornerKernel.rawCheck f21333 t21333 c21333.box = true := check_of_batch batchCheckOK 8 rfl
theorem area21333 : StrictCut c21333 := physical c21333 f21333 t21333 check21333
theorem check21335 : FifthStrict.CornerKernel.rawCheck f21335 t21335 c21335.box = true := check_of_batch batchCheckOK 9 rfl
theorem area21335 : StrictCut c21335 := physical c21335 f21335 t21335 check21335
theorem check21341 : FifthStrict.CornerKernel.rawCheck f21341 t21341 c21341.box = true := check_of_batch batchCheckOK 10 rfl
theorem area21341 : StrictCut c21341 := physical c21341 f21341 t21341 check21341
theorem check21356 : FifthStrict.CornerKernel.rawCheck f21356 t21356 c21356.box = true := check_of_batch batchCheckOK 11 rfl
theorem area21356 : StrictCut c21356 := physical c21356 f21356 t21356 check21356
theorem check21360 : FifthStrict.CornerKernel.rawCheck f21360 t21360 c21360.box = true := check_of_batch batchCheckOK 12 rfl
theorem area21360 : StrictCut c21360 := physical c21360 f21360 t21360 check21360
theorem check21413 : FifthStrict.CornerKernel.rawCheck f21413 t21413 c21413.box = true := check_of_batch batchCheckOK 13 rfl
theorem area21413 : StrictCut c21413 := physical c21413 f21413 t21413 check21413
theorem check21415 : FifthStrict.CornerKernel.rawCheck f21415 t21415 c21415.box = true := check_of_batch batchCheckOK 14 rfl
theorem area21415 : StrictCut c21415 := physical c21415 f21415 t21415 check21415
theorem check21418 : FifthStrict.CornerKernel.rawCheck f21418 t21418 c21418.box = true := check_of_batch batchCheckOK 15 rfl
theorem area21418 : StrictCut c21418 := physical c21418 f21418 t21418 check21418
theorem check21419 : FifthStrict.CornerKernel.rawCheck f21419 t21419 c21419.box = true := check_of_batch batchCheckOK 16 rfl
theorem area21419 : StrictCut c21419 := physical c21419 f21419 t21419 check21419
theorem check21441 : FifthStrict.CornerKernel.rawCheck f21441 t21441 c21441.box = true := check_of_batch batchCheckOK 17 rfl
theorem area21441 : StrictCut c21441 := physical c21441 f21441 t21441 check21441
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area21280
  · exact area21285
  · exact area21288
  · exact area21309
  · exact area21322
  · exact area21323
  · exact area21331
  · exact area21332
  · exact area21333
  · exact area21335
  · exact area21341
  · exact area21356
  · exact area21360
  · exact area21413
  · exact area21415
  · exact area21418
  · exact area21419
  · exact area21441
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0319
