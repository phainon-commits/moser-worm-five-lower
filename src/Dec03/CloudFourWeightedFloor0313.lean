import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0313
def c20196 : Cut := ⟨20196,[(0,4716158501352293),(122030601222490594,123799160660497704),(10611356628042660,14148475504056880),(0,1359848396685639),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f20196 : AnnotatedLeaf := [⟨⟨22978687843925242,[9, 1, 11, 4, 7, 12, 0]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨12474210039623233,[9, 5, 1, 4, 7, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨36604696154379459,[9, 2, 1, 11, 6, 4, 7, 12]⟩,(.rotate 6 .terminal)⟩]
def t20196 : CornerProof.Search := .done
def c20198 : Cut := ⟨20198,[(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(0,2719696793371278),(4305441243766194,6458161865649291),(-2719696793371279,0),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]⟩
def f20198 : AnnotatedLeaf := [⟨⟨17368727374853853,[0, 2, 3, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 3 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨42054983912591828,[0, 8, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨12633882750482254,[0, 9, 8, 3, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 3 true) (.cut 0 3 true (.side 3 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t20198 : CornerProof.Search := .done
def c20216 : Cut := ⟨20216,[(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-1359848396685640,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f20216 : AnnotatedLeaf := [⟨⟨15340745654009813,[9, 2, 10, 1, 6, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨10482888916782681,[9, 2, 3, 1, 6, 4, 7, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨46233959467135440,[4, 7, 0, 9, 8, 5, 1, 6]⟩,(.rotate 7 .terminal)⟩]
def t20216 : CornerProof.Search := .done
def c20250 : Cut := ⟨20250,[(56593902016227524,61310060517579817),(207805733965835432,208690013684838987),(4421398595017775,5305678314021330),(12238635570170752,13598483966856391),(-7592206442346023,-6458161865649292),(2719696793371278,4079545190056917),(-8610882487532389,-6599471131013310),(2719696793371278,3059658892542687),(-2152720621883098,-1076360310941549)]⟩
def f20250 : AnnotatedLeaf := [⟨⟨14035431273154409,[0, 7, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨19781823140819014,[0, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨38240339623954512,[0, 9, 7, 2, 10, 1, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t20250 : CornerProof.Search := .done
def c20251 : Cut := ⟨20251,[(58951981266903670,66026219018932111),(205152894808824767,208690013684838987),(3537118876014220,5305678314021330),(13598483966856391,16318180760227669),(-7534522176590841,-5381801554707744),(5439393586742556,6799241983428195),(-9149062643003164,-8610882487532389),(1359848396685639,2039772595028458),(-2152720621883098,-1614540466412324)]⟩
def f20251 : AnnotatedLeaf := [⟨⟨717244717806905,[8, 1, 4, 12, 0, 9]⟩,(.rotate 1 .terminal)⟩,⟨⟨56071757817325155,[0, 9, 7, 8, 1, 6, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨15268591502795874,[0, 9, 8, 1, 6, 12]⟩,(.rotate 3 .terminal)⟩]
def t20251 : CornerProof.Search := .done
def c20275 : Cut := ⟨20275,[(61310060517579817,63668139768255964),(208690013684838987,212227132560853208),(4421398595017775,5305678314021330),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-9687242798473938,-9149062643003164),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def f20275 : AnnotatedLeaf := [⟨⟨1715425565636252,[0, 9, 2, 8, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10561006842709575,[0, 9, 2, 8, 10, 1, 6, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨59781161629582108,[0, 9, 7, 2, 8, 10, 1, 6, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩]
def t20275 : CornerProof.Search := .done
def c20284 : Cut := ⟨20284,[(64847179393594037,66026219018932111),(208690013684838987,212227132560853208),(5305678314021330,6189958033024885),(17678029156913308,18357953355256127),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f20284 : AnnotatedLeaf := [⟨⟨2901748068020939,[2, 10, 1, 3, 6, 0, 9]⟩,(.rotate 4 .terminal)⟩,⟨⟨37957213769807233,[0, 2, 10, 3, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨31198632200099762,[0, 9, 7, 8, 10, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t20284 : CornerProof.Search := .done
def c20302 : Cut := ⟨20302,[(0,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(5439393586742556,8159090380113834),(12916323731298582,15069044353181679),(0,5439393586742556),(0,4305441243766194)]⟩
def f20302 : AnnotatedLeaf := [⟨⟨48852552082991872,[0, 1, 6, 4, 7]⟩,.terminal⟩,⟨⟨12782600630159883,[0, 8, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10422441324776180,[0, 8, 3, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩]
def t20302 : CornerProof.Search := .done
def c20305 : Cut := ⟨20305,[(0,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(10763603109415485,12908704361305013),(0,2719696793371278),(12916323731298582,15069044353181679),(0,5439393586742556),(0,4305441243766194)]⟩
def f20305 : AnnotatedLeaf := [⟨⟨2339174618430224,[0, 9, 10, 1, 11, 4, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨30313216906452386,[0, 9, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨39405202513045324,[0, 8, 1, 11, 4, 7, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def t20305 : CornerProof.Search := .done
def c20308 : Cut := ⟨20308,[(0,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(8159090380113834,10878787173485113),(12916323731298582,15069044353181679),(0,5439393586742556),(0,4305441243766194)]⟩
def f20308 : AnnotatedLeaf := [⟨⟨16324231940802192,[0, 9, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8269065472768054,[0, 9, 8, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩,⟨⟨47464296624357688,[0, 8, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩]
def t20308 : CornerProof.Search := .done
def c20309 : Cut := ⟨20309,[(0,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(8540721449369538,10878787173485113),(10763603109415485,11816367440613375),(10878787173485113,13598483966856391),(12916323731298582,15069044353181679),(0,5351391808871857),(0,4305441243766194)]⟩
def f20309 : AnnotatedLeaf := [⟨⟨4183817756989184,[0, 9, 10, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8331570039607974,[0, 9, 1, 6, 4, 7, 12]⟩,(.cut 2 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨59542206241330776,[0, 9, 8, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩]
def t20309 : CornerProof.Search := .done
def c20317 : Cut := ⟨20317,[(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(0,7074237752028440),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(-2152720621883098,0)]⟩
def f20317 : AnnotatedLeaf := [⟨⟨22801000806614334,[0, 9, 8, 10, 1, 4, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21258881104513890,[2, 3, 1, 6, 4, 7, 0]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩,⟨⟨27997712126799711,[8, 3, 1, 6, 4, 0]⟩,(.cut 2 5 true (.side 6 true) .terminal .terminal)⟩]
def t20317 : CornerProof.Search := .done
def c20318 : Cut := ⟨20318,[(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(0,7074237752028440),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(-2152720621883098,0)]⟩
def f20318 : AnnotatedLeaf := [⟨⟨22801000806614334,[0, 9, 8, 10, 1, 4, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21258881104513890,[2, 3, 1, 6, 4, 7, 0]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩,⟨⟨27997712126799711,[8, 3, 1, 6, 4, 0]⟩,(.rotate 5 .terminal)⟩]
def t20318 : CornerProof.Search := .done
def c20382 : Cut := ⟨20382,[(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-2690900777353873,-2152720621883098),(-6799241983428197,-5439393586742557),(-3229080932824647,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,0)]⟩
def f20382 : AnnotatedLeaf := [⟨⟨17190319706735291,[5, 0, 2, 1, 11, 8]⟩,(.rotate 1 .terminal)⟩,⟨⟨1399123425743932,[0, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨53468150905448712,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t20382 : CornerProof.Search := .done
def c20384 : Cut := ⟨20384,[(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-5099431487571148),(-3229080932824647,-2690900777353873),(-8499052479285246,-8159090380113836),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f20384 : AnnotatedLeaf := [⟨⟨16917906243514960,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨17443339770888395,[0, 9, 6, 2, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨37696348023524579,[2, 10, 1, 3, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t20384 : CornerProof.Search := .done
def c20389 : Cut := ⟨20389,[(0,9432317002704587),(309497901651244261,311266461089251372),(7074237752028440,8842797190035550),(-16318180760227671,-12238635570170754),(8717761913889144,12916323731298582),(-14958332363542032,-12238635570170754),(16145404664123228,16683584819594002),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]⟩
def f20389 : AnnotatedLeaf := [⟨⟨7347363168543645,[9, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨28863537153554627,[5, 12, 9, 10, 1, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨35846693715829662,[5, 12, 9, 7, 1, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩]
def t20389 : CornerProof.Search := .done
def c20408 : Cut := ⟨20408,[(66026219018932111,70742377520284405),(337794852659358022,339563412097365133),(0,3537118876014220),(-8159090380113836,-5439393586742557),(-5381801554707744,-4305441243766195),(-8159090380113836,-5439393586742557),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f20408 : AnnotatedLeaf := [⟨⟨2830077711565042,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨15398647230069966,[0, 6, 2, 7, 10, 1, 3, 5, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨53828869096292926,[0, 6, 2, 7, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t20408 : CornerProof.Search := .done
def c20409 : Cut := ⟨20409,[(66026219018932111,70742377520284405),(337794852659358022,339563412097365133),(0,3537118876014220),(-8159090380113836,-5439393586742557),(-5381801554707744,-4305441243766195),(-8159090380113836,-5439393586742557),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f20409 : AnnotatedLeaf := [⟨⟨2830077711565042,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨15398647230069966,[0, 6, 2, 7, 10, 1, 3, 5, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨53828869096292926,[0, 6, 2, 7, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t20409 : CornerProof.Search := .done
def cuts : List Cut := [c20196,c20198,c20216,c20250,c20251,c20275,c20284,c20302,c20305,c20308,c20309,c20317,c20318,c20382,c20384,c20389,c20408,c20409]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f20196,t20196,c20196.box),(f20198,t20198,c20198.box),(f20216,t20216,c20216.box),(f20250,t20250,c20250.box),(f20251,t20251,c20251.box),(f20275,t20275,c20275.box),(f20284,t20284,c20284.box),(f20302,t20302,c20302.box),(f20305,t20305,c20305.box),(f20308,t20308,c20308.box),(f20309,t20309,c20309.box),(f20317,t20317,c20317.box),(f20318,t20318,c20318.box),(f20382,t20382,c20382.box),(f20384,t20384,c20384.box),(f20389,t20389,c20389.box),(f20408,t20408,c20408.box),(f20409,t20409,c20409.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check20196 : FifthStrict.CornerKernel.rawCheck f20196 t20196 c20196.box = true := check_of_batch batchCheckOK 0 rfl
theorem area20196 : StrictCut c20196 := physical c20196 f20196 t20196 check20196
theorem check20198 : FifthStrict.CornerKernel.rawCheck f20198 t20198 c20198.box = true := check_of_batch batchCheckOK 1 rfl
theorem area20198 : StrictCut c20198 := physical c20198 f20198 t20198 check20198
theorem check20216 : FifthStrict.CornerKernel.rawCheck f20216 t20216 c20216.box = true := check_of_batch batchCheckOK 2 rfl
theorem area20216 : StrictCut c20216 := physical c20216 f20216 t20216 check20216
theorem check20250 : FifthStrict.CornerKernel.rawCheck f20250 t20250 c20250.box = true := check_of_batch batchCheckOK 3 rfl
theorem area20250 : StrictCut c20250 := physical c20250 f20250 t20250 check20250
theorem check20251 : FifthStrict.CornerKernel.rawCheck f20251 t20251 c20251.box = true := check_of_batch batchCheckOK 4 rfl
theorem area20251 : StrictCut c20251 := physical c20251 f20251 t20251 check20251
theorem check20275 : FifthStrict.CornerKernel.rawCheck f20275 t20275 c20275.box = true := check_of_batch batchCheckOK 5 rfl
theorem area20275 : StrictCut c20275 := physical c20275 f20275 t20275 check20275
theorem check20284 : FifthStrict.CornerKernel.rawCheck f20284 t20284 c20284.box = true := check_of_batch batchCheckOK 6 rfl
theorem area20284 : StrictCut c20284 := physical c20284 f20284 t20284 check20284
theorem check20302 : FifthStrict.CornerKernel.rawCheck f20302 t20302 c20302.box = true := check_of_batch batchCheckOK 7 rfl
theorem area20302 : StrictCut c20302 := physical c20302 f20302 t20302 check20302
theorem check20305 : FifthStrict.CornerKernel.rawCheck f20305 t20305 c20305.box = true := check_of_batch batchCheckOK 8 rfl
theorem area20305 : StrictCut c20305 := physical c20305 f20305 t20305 check20305
theorem check20308 : FifthStrict.CornerKernel.rawCheck f20308 t20308 c20308.box = true := check_of_batch batchCheckOK 9 rfl
theorem area20308 : StrictCut c20308 := physical c20308 f20308 t20308 check20308
theorem check20309 : FifthStrict.CornerKernel.rawCheck f20309 t20309 c20309.box = true := check_of_batch batchCheckOK 10 rfl
theorem area20309 : StrictCut c20309 := physical c20309 f20309 t20309 check20309
theorem check20317 : FifthStrict.CornerKernel.rawCheck f20317 t20317 c20317.box = true := check_of_batch batchCheckOK 11 rfl
theorem area20317 : StrictCut c20317 := physical c20317 f20317 t20317 check20317
theorem check20318 : FifthStrict.CornerKernel.rawCheck f20318 t20318 c20318.box = true := check_of_batch batchCheckOK 12 rfl
theorem area20318 : StrictCut c20318 := physical c20318 f20318 t20318 check20318
theorem check20382 : FifthStrict.CornerKernel.rawCheck f20382 t20382 c20382.box = true := check_of_batch batchCheckOK 13 rfl
theorem area20382 : StrictCut c20382 := physical c20382 f20382 t20382 check20382
theorem check20384 : FifthStrict.CornerKernel.rawCheck f20384 t20384 c20384.box = true := check_of_batch batchCheckOK 14 rfl
theorem area20384 : StrictCut c20384 := physical c20384 f20384 t20384 check20384
theorem check20389 : FifthStrict.CornerKernel.rawCheck f20389 t20389 c20389.box = true := check_of_batch batchCheckOK 15 rfl
theorem area20389 : StrictCut c20389 := physical c20389 f20389 t20389 check20389
theorem check20408 : FifthStrict.CornerKernel.rawCheck f20408 t20408 c20408.box = true := check_of_batch batchCheckOK 16 rfl
theorem area20408 : StrictCut c20408 := physical c20408 f20408 t20408 check20408
theorem check20409 : FifthStrict.CornerKernel.rawCheck f20409 t20409 c20409.box = true := check_of_batch batchCheckOK 17 rfl
theorem area20409 : StrictCut c20409 := physical c20409 f20409 t20409 check20409
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area20196
  · exact area20198
  · exact area20216
  · exact area20250
  · exact area20251
  · exact area20275
  · exact area20284
  · exact area20302
  · exact area20305
  · exact area20308
  · exact area20309
  · exact area20317
  · exact area20318
  · exact area20382
  · exact area20384
  · exact area20389
  · exact area20408
  · exact area20409
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0313
