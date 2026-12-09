import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0390
def c34319 : Cut := ⟨34319,[(0,589519812669036),(116724922908469264,120262041784483484),(1326419578505332,1768559438007110),(0,1359848396685639),(8610882487532388,10763603109415485),(0,1359848396685639),(8610882487532388,10763603109415485),(-1699810495857050,-1359848396685640),(2152720621883097,4305441243766194)]⟩
def f34319 : AnnotatedLeaf := [⟨⟨24553603623203326,[4, 12, 0, 8, 5, 10, 1, 6]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨8373376117954953,[4, 12, 0, 5, 10, 1, 6]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨39130614296769655,[0, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t34319 : CornerProof.Search := .done
def c34324 : Cut := ⟨34324,[(0,1179039625338073),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(0,2719696793371278),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(-2719696793371279,0),(5381801554707742,5650891632443129)]⟩
def f34324 : AnnotatedLeaf := [⟨⟨20637672874543289,[0, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨23885422777061657,[4, 12, 0, 8, 1, 11, 6]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨27534498386322988,[0, 9, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t34324 : CornerProof.Search := .done
def c34333 : Cut := ⟨34333,[(0,2358079250676146),(122914880941494149,123799160660497704),(0,3537118876014220),(2719696793371278,4079545190056917),(8341792409797000,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-1359848396685640,0),(2152720621883097,4305441243766194)]⟩
def f34333 : AnnotatedLeaf := [⟨⟨10256163588252419,[0, 8, 10, 1, 4, 7, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨15705307215986654,[0, 8, 5, 10, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨46096123233688862,[0, 2, 10, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩]
def t34333 : CornerProof.Search := .done
def c34347 : Cut := ⟨34347,[(0,9432317002704587),(152096111668611465,155633230544625685),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(8610882487532388,9687242798473936),(13598483966856391,16318180760227669),(15069044353181679,17221764975064777),(0,2719696793371278),(0,4305441243766194)]⟩
def f34347 : AnnotatedLeaf := [⟨⟨18457084212795890,[0, 2, 1, 3, 5, 6, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨19056217095028946,[0, 8, 3, 5, 6, 7, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨34544292730103099,[0, 9, 8, 3, 5, 6, 7]⟩,(.rotate 6 .terminal)⟩]
def t34347 : CornerProof.Search := .done
def c34354 : Cut := ⟨34354,[(2358079250676146,3537118876014219),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-679924198342820,0),(8610882487532388,10763603109415485),(2719696793371278,3399620991714097),(9687242798473936,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]⟩
def f34354 : AnnotatedLeaf := [⟨⟨41505270578907313,[0, 9, 8, 5, 10, 1, 11, 6, 4]⟩,(.rotate 8 .terminal)⟩,⟨⟨17668579704175160,[0, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨12883743754845461,[0, 9, 2, 3, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 3 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t34354 : CornerProof.Search := .done
def c34355 : Cut := ⟨34355,[(2358079250676146,4716158501352293),(116724922908469264,120262041784483484),(7074237752028440,14148475504056880),(0,1359848396685639),(10763603109415485,11527990066969825),(-5439393586742557,-4079545190056918),(11839963420357033,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f34355 : AnnotatedLeaf := [⟨⟨11651143833404091,[7, 0, 9, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨33073695526786863,[0, 2, 5, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨27332754677736980,[0, 2, 10, 1, 4, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t34355 : CornerProof.Search := .done
def c34356 : Cut := ⟨34356,[(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(0,852245340812905),(12916323731298582,13325886125443239),(-2039772595028460,-1359848396685640),(11839963420357033,12378143575827807),(-2719696793371279,-172304839439433),(2152720621883097,4305441243766194)]⟩
def f34356 : AnnotatedLeaf := [⟨⟨4072774482449903,[7, 0, 9, 1, 11, 4]⟩,.terminal⟩,⟨⟨17482548559072396,[0, 9, 10, 1, 4, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨50502270996405636,[0, 8, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩]
def t34356 : CornerProof.Search := .done
def c34357 : Cut := ⟨34357,[(2358079250676146,4716158501352293),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(9149062643003162,9687242798473936),(1359848396685639,2719696793371278),(10763603109415485,11839963420357033),(0,2719696793371278),(2152720621883097,4305441243766194)]⟩
def f34357 : AnnotatedLeaf := [⟨⟨41505270578907313,[0, 9, 8, 5, 10, 1, 11, 6, 4]⟩,(.rotate 8 .terminal)⟩,⟨⟨17668579704175160,[0, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨12883743754845461,[0, 9, 2, 3, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 3 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t34357 : CornerProof.Search := .done
def c34361 : Cut := ⟨34361,[(4716158501352293,5895198126690366),(120262041784483484,123799160660497704),(3537118876014220,5305678314021330),(5439393586742556,6799241983428195),(10763603109415485,11839963420357033),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(-2719696793371279,0),(4305441243766194,4574531321501581)]⟩
def f34361 : AnnotatedLeaf := [⟨⟨24553603623203326,[4, 12, 0, 8, 5, 10, 1, 6]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨8373376117954953,[4, 12, 0, 5, 10, 1, 6]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨39130614296769655,[0, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t34361 : CornerProof.Search := .done
def c34364 : Cut := ⟨34364,[(4716158501352293,5895198126690366),(120262041784483484,127336279536511924),(0,7074237752028440),(8159090380113834,9518938776799473),(3767261088295419,4305441243766194),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(2719696793371278,5439393586742556),(0,2152720621883097)]⟩
def f34364 : AnnotatedLeaf := [⟨⟨11849749994548889,[0, 2, 5, 3, 10, 11, 4, 7]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨29015356811642612,[0, 2, 3, 10, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨31192487231736434,[0, 8, 5, 10, 1, 6, 4]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩]
def t34364 : CornerProof.Search := .done
def c34373 : Cut := ⟨34373,[(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(-1359848396685640,0),(6458161865649291,8610882487532388),(0,1359848396685639),(6458161865649291,8610882487532388),(0,2719696793371278),(0,4305441243766194)]⟩
def f34373 : AnnotatedLeaf := [⟨⟨41505270578907313,[0, 9, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨17668579704175160,[0, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨12883743754845461,[0, 9, 2, 3, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 3 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t34373 : CornerProof.Search := .done
def c34377 : Cut := ⟨34377,[(7074237752028440,7663757564697476),(123799160660497704,127336279536511924),(6632097892526662,7074237752028440),(14958332363542030,16318180760227669),(6458161865649291,8610882487532388),(6799241983428195,8159090380113834),(8610882487532388,10763603109415485),(-849905247928525,-679924198342820),(2152720621883097,3229080932824645)]⟩
def f34377 : AnnotatedLeaf := [⟨⟨26568932967283029,[12, 0, 2, 1, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩,⟨⟨1374114611354847,[0, 9, 2, 3, 1, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) .terminal)⟩,⟨⟨44114546459290059,[12, 0, 9, 8, 5, 10, 1, 4, 7]⟩,(.cut 2 7 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t34377 : CornerProof.Search := .done
def c34378 : Cut := ⟨34378,[(7074237752028440,8253277377366513),(123799160660497704,127336279536511924),(6189958033024885,7074237752028440),(1359848396685639,2719696793371278),(8610882487532388,10763603109415485),(0,1359848396685639),(8610882487532388,10763603109415485),(-3059658892542689,-2719696793371279),(1614540466412322,2152720621883097)]⟩
def f34378 : AnnotatedLeaf := [⟨⟨24553603623203326,[4, 12, 0, 8, 5, 10, 1, 6]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨8373376117954953,[4, 12, 0, 5, 10, 1, 6]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨39130614296769655,[0, 2, 10, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩]
def t34378 : CornerProof.Search := .done
def c34379 : Cut := ⟨34379,[(7074237752028440,9432317002704587),(120262041784483484,123799160660497704),(6632097892526662,7074237752028440),(5439393586742556,6799241983428195),(10763603109415485,12916323731298582),(0,2719696793371278),(10763603109415485,12916323731298582),(-3399620991714099,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f34379 : AnnotatedLeaf := [⟨⟨24553603623203326,[4, 12, 0, 8, 5, 10, 1, 6]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨8373376117954953,[4, 12, 0, 5, 10, 1, 6]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨39130614296769655,[0, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t34379 : CornerProof.Search := .done
def c34388 : Cut := ⟨34388,[(9432317002704587,10611356628042660),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(10763603109415485,12916323731298582),(0,2719696793371278),(10763603109415485,12916323731298582),(-4759469388399738,-4079545190056918),(0,4305441243766194)]⟩
def f34388 : AnnotatedLeaf := [⟨⟨23157471214371967,[9, 1, 6, 4, 7, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨29487880868184313,[0, 2, 1, 6, 4, 7, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19412241955371655,[9, 8, 1, 6, 4, 7, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩]
def t34388 : CornerProof.Search := .done
def c34402 : Cut := ⟨34402,[(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(10763603109415485,11839963420357033),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(-1359848396685640,0),(1614540466412322,2152720621883097)]⟩
def f34402 : AnnotatedLeaf := [⟨⟨18284385199859985,[0, 9, 8, 2, 1, 3, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨39240834673473980,[0, 9, 8, 2, 1, 3, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨14532374164593970,[4, 0, 9, 8, 5, 1, 3, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def t34402 : CornerProof.Search := .done
def c34412 : Cut := ⟨34412,[(11790396253380733,12969435878718806),(137947636164554584,141484755040568805),(10611356628042660,11495636347046215),(12238635570170752,13598483966856391),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(-1359848396685640,0),(2152720621883097,4305441243766194)]⟩
def f34412 : AnnotatedLeaf := [⟨⟨34358549691292051,[0, 9, 2, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨19292785183618196,[4, 12, 0, 9, 8, 1, 6]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨18406259163017688,[0, 9, 8, 1, 11, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t34412 : CornerProof.Search := .done
def c34414 : Cut := ⟨34414,[(11790396253380733,14148475504056880),(137947636164554584,139716195602561694),(7074237752028440,10611356628042660),(0,2719696793371278),(3229080932824645,4305441243766194),(-2719696793371279,-1359848396685640),(3767261088295419,4305441243766194),(-2719696793371279,-1359848396685640),(0,2152720621883097)]⟩
def f34414 : AnnotatedLeaf := [⟨⟨16741398861076047,[0, 9, 8, 10, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3152759763005087,[4, 0, 9, 8, 10, 1]⟩,.terminal⟩,⟨⟨52163435413846801,[4, 0, 9, 8, 3, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t34414 : CornerProof.Search := .done
def cuts : List Cut := [c34319,c34324,c34333,c34347,c34354,c34355,c34356,c34357,c34361,c34364,c34373,c34377,c34378,c34379,c34388,c34402,c34412,c34414]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f34319,t34319,c34319.box),(f34324,t34324,c34324.box),(f34333,t34333,c34333.box),(f34347,t34347,c34347.box),(f34354,t34354,c34354.box),(f34355,t34355,c34355.box),(f34356,t34356,c34356.box),(f34357,t34357,c34357.box),(f34361,t34361,c34361.box),(f34364,t34364,c34364.box),(f34373,t34373,c34373.box),(f34377,t34377,c34377.box),(f34378,t34378,c34378.box),(f34379,t34379,c34379.box),(f34388,t34388,c34388.box),(f34402,t34402,c34402.box),(f34412,t34412,c34412.box),(f34414,t34414,c34414.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check34319 : FifthStrict.CornerKernel.rawCheck f34319 t34319 c34319.box = true := check_of_batch batchCheckOK 0 rfl
theorem area34319 : StrictCut c34319 := physical c34319 f34319 t34319 check34319
theorem check34324 : FifthStrict.CornerKernel.rawCheck f34324 t34324 c34324.box = true := check_of_batch batchCheckOK 1 rfl
theorem area34324 : StrictCut c34324 := physical c34324 f34324 t34324 check34324
theorem check34333 : FifthStrict.CornerKernel.rawCheck f34333 t34333 c34333.box = true := check_of_batch batchCheckOK 2 rfl
theorem area34333 : StrictCut c34333 := physical c34333 f34333 t34333 check34333
theorem check34347 : FifthStrict.CornerKernel.rawCheck f34347 t34347 c34347.box = true := check_of_batch batchCheckOK 3 rfl
theorem area34347 : StrictCut c34347 := physical c34347 f34347 t34347 check34347
theorem check34354 : FifthStrict.CornerKernel.rawCheck f34354 t34354 c34354.box = true := check_of_batch batchCheckOK 4 rfl
theorem area34354 : StrictCut c34354 := physical c34354 f34354 t34354 check34354
theorem check34355 : FifthStrict.CornerKernel.rawCheck f34355 t34355 c34355.box = true := check_of_batch batchCheckOK 5 rfl
theorem area34355 : StrictCut c34355 := physical c34355 f34355 t34355 check34355
theorem check34356 : FifthStrict.CornerKernel.rawCheck f34356 t34356 c34356.box = true := check_of_batch batchCheckOK 6 rfl
theorem area34356 : StrictCut c34356 := physical c34356 f34356 t34356 check34356
theorem check34357 : FifthStrict.CornerKernel.rawCheck f34357 t34357 c34357.box = true := check_of_batch batchCheckOK 7 rfl
theorem area34357 : StrictCut c34357 := physical c34357 f34357 t34357 check34357
theorem check34361 : FifthStrict.CornerKernel.rawCheck f34361 t34361 c34361.box = true := check_of_batch batchCheckOK 8 rfl
theorem area34361 : StrictCut c34361 := physical c34361 f34361 t34361 check34361
theorem check34364 : FifthStrict.CornerKernel.rawCheck f34364 t34364 c34364.box = true := check_of_batch batchCheckOK 9 rfl
theorem area34364 : StrictCut c34364 := physical c34364 f34364 t34364 check34364
theorem check34373 : FifthStrict.CornerKernel.rawCheck f34373 t34373 c34373.box = true := check_of_batch batchCheckOK 10 rfl
theorem area34373 : StrictCut c34373 := physical c34373 f34373 t34373 check34373
theorem check34377 : FifthStrict.CornerKernel.rawCheck f34377 t34377 c34377.box = true := check_of_batch batchCheckOK 11 rfl
theorem area34377 : StrictCut c34377 := physical c34377 f34377 t34377 check34377
theorem check34378 : FifthStrict.CornerKernel.rawCheck f34378 t34378 c34378.box = true := check_of_batch batchCheckOK 12 rfl
theorem area34378 : StrictCut c34378 := physical c34378 f34378 t34378 check34378
theorem check34379 : FifthStrict.CornerKernel.rawCheck f34379 t34379 c34379.box = true := check_of_batch batchCheckOK 13 rfl
theorem area34379 : StrictCut c34379 := physical c34379 f34379 t34379 check34379
theorem check34388 : FifthStrict.CornerKernel.rawCheck f34388 t34388 c34388.box = true := check_of_batch batchCheckOK 14 rfl
theorem area34388 : StrictCut c34388 := physical c34388 f34388 t34388 check34388
theorem check34402 : FifthStrict.CornerKernel.rawCheck f34402 t34402 c34402.box = true := check_of_batch batchCheckOK 15 rfl
theorem area34402 : StrictCut c34402 := physical c34402 f34402 t34402 check34402
theorem check34412 : FifthStrict.CornerKernel.rawCheck f34412 t34412 c34412.box = true := check_of_batch batchCheckOK 16 rfl
theorem area34412 : StrictCut c34412 := physical c34412 f34412 t34412 check34412
theorem check34414 : FifthStrict.CornerKernel.rawCheck f34414 t34414 c34414.box = true := check_of_batch batchCheckOK 17 rfl
theorem area34414 : StrictCut c34414 := physical c34414 f34414 t34414 check34414
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area34319
  · exact area34324
  · exact area34333
  · exact area34347
  · exact area34354
  · exact area34355
  · exact area34356
  · exact area34357
  · exact area34361
  · exact area34364
  · exact area34373
  · exact area34377
  · exact area34378
  · exact area34379
  · exact area34388
  · exact area34402
  · exact area34412
  · exact area34414
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0390
