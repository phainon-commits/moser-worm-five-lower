import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0281
def c15624 : Cut := ⟨15624,[(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(8072702332061613,8610882487532388),(-14958332363542032,-13598483966856393),(9149062643003162,9687242798473936),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]⟩
def f15624 : AnnotatedLeaf := [⟨⟨11498108947141909,[9, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 7 true) .terminal .terminal))⟩,⟨⟨10416976981242037,[7, 0, 2, 8, 3, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨50142508109543988,[9, 2, 8, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t15624 : CornerProof.Search := .done
def c15625 : Cut := ⟨15625,[(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(8072702332061613,8610882487532388),(-14958332363542032,-13598483966856393),(9149062643003162,9687242798473936),(-4079545190056918,-2719696793371279),(2152720621883097,4132572913941384)]⟩
def f15625 : AnnotatedLeaf := [⟨⟨29263005143465697,[0, 2, 8, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨12450586966224215,[0, 2, 8, 5, 1, 11, 6, 4, 7]⟩,.terminal⟩,⟨⟨30344001928238022,[0, 2, 8, 3, 10, 1, 11, 6, 4, 7]⟩,(.rotate 9 .terminal)⟩]
def t15625 : CornerProof.Search := .done
def c15635 : Cut := ⟨15635,[(0,2358079250676146),(125567720098504814,127336279536511924),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f15635 : AnnotatedLeaf := [⟨⟨33121808271284495,[7, 9, 2, 3, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 6 true) .terminal .terminal))⟩,⟨⟨21869459686442391,[0, 2, 8, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨17066326080201048,[0, 2, 8, 10, 1, 4, 7]⟩,(.rotate 6 .terminal)⟩]
def t15635 : CornerProof.Search := .done
def c15642 : Cut := ⟨15642,[(0,4716158501352293),(123799160660497704,124241300519999481),(0,3537118876014220),(-14958332363542032,-13598483966856393),(10225422953944710,10494513031680097),(-16089026802547954,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(3169437421087571,4305441243766194)]⟩
def f15642 : AnnotatedLeaf := [⟨⟨23668435744135245,[7, 9, 8, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨13304924715452792,[0, 2, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨35084233578339897,[9, 8, 10, 1, 11, 6, 4, 7]⟩,.terminal⟩]
def t15642 : CornerProof.Search := .done
def c15647 : Cut := ⟨15647,[(0,4716158501352293),(123799160660497704,125567720098504814),(0,3537118876014220),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-2719696793371279,0),(6458161865649291,8610882487532388)]⟩
def f15647 : AnnotatedLeaf := [⟨⟨1743769780539041,[4, 7, 9, 0, 2, 8, 1, 11]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨37742363786904417,[0, 8, 5, 1, 11, 4, 7, 9]⟩,(.rotate 4 .terminal)⟩,⟨⟨32571460470484476,[0, 2, 1, 11, 6, 4, 7, 12, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t15647 : CornerProof.Search := .done
def c15653 : Cut := ⟨15653,[(0,4716158501352293),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]⟩
def f15653 : AnnotatedLeaf := [⟨⟨33013575603311706,[0, 8, 1, 11, 4, 7, 9]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨18272020477011046,[7, 0, 2, 10, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨20771997957605182,[0, 8, 10, 1, 6, 4, 7, 9]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t15653 : CornerProof.Search := .done
def c15655 : Cut := ⟨15655,[(0,4716158501352293),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f15655 : AnnotatedLeaf := [⟨⟨13893531279634467,[4, 7, 9, 8, 10, 1, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨24412246007193708,[4, 7, 0, 2, 8, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨33751816751099760,[4, 7, 12, 0, 8, 5, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t15655 : CornerProof.Search := .done
def c15659 : Cut := ⟨15659,[(0,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f15659 : AnnotatedLeaf := [⟨⟨23668435744135245,[7, 9, 8, 1, 11, 4]⟩,.terminal⟩,⟨⟨13304924715452792,[0, 2, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨35084233578339897,[9, 8, 10, 1, 11, 6, 4, 7]⟩,(.rotate 7 .terminal)⟩]
def t15659 : CornerProof.Search := .done
def c15660 : Cut := ⟨15660,[(0,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(4305441243766194,6149265371527502)]⟩
def f15660 : AnnotatedLeaf := [⟨⟨23668435744135245,[7, 9, 8, 1, 11, 4]⟩,.terminal⟩,⟨⟨13304924715452792,[0, 2, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨35084233578339897,[9, 8, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩]
def t15660 : CornerProof.Search := .done
def c15670 : Cut := ⟨15670,[(1179039625338073,2358079250676146),(125567720098504814,127336279536511924),(0,3537118876014220),(-16318180760227671,-14958332363542032),(6996342021120065,7534522176590839),(-16318180760227671,-13598483966856393),(8610882487532388,9149062643003162),(-5439393586742557,-2719696793371279),(2219989268221264,4305441243766194)]⟩
def f15670 : AnnotatedLeaf := [⟨⟨29263005143465697,[0, 2, 8, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨12450586966224215,[0, 2, 8, 5, 1, 11, 6, 4, 7]⟩,.terminal⟩,⟨⟨30344001928238022,[0, 2, 8, 3, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t15670 : CornerProof.Search := .done
def c15671 : Cut := ⟨15671,[(1179039625338073,2358079250676146),(125567720098504814,127336279536511924),(0,3537118876014220),(-14958332363542032,-13598483966856393),(6996342021120065,7534522176590839),(-16318180760227671,-13598483966856393),(8610882487532388,9149062643003162),(-5439393586742557,-2719696793371279),(2558355156576745,4305441243766194)]⟩
def f15671 : AnnotatedLeaf := [⟨⟨29263005143465697,[0, 2, 8, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 3 8 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩,⟨⟨12450586966224215,[0, 2, 8, 5, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨30344001928238022,[0, 2, 8, 3, 10, 1, 11, 6, 4, 7]⟩,(.cut 3 8 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩]
def t15671 : CornerProof.Search := .done
def c15683 : Cut := ⟨15683,[(14148475504056880,18864634005409174),(136179076726547474,137947636164554584),(0,7074237752028440),(0,1359848396685639),(4305441243766194,5381801554707742),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]⟩
def f15683 : AnnotatedLeaf := [⟨⟨15892885527173555,[0, 2, 10, 1, 11, 6, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13160727021431763,[0, 2, 10, 1, 11, 6, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨43003981489322617,[0, 8, 10, 1, 11, 6, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t15683 : CornerProof.Search := .done
def c15684 : Cut := ⟨15684,[(14148475504056880,18864634005409174),(136179076726547474,137947636164554584),(7074237752028440,14148475504056880),(0,1359848396685639),(4305441243766194,5381801554707742),(-2719696793371279,0),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f15684 : AnnotatedLeaf := [⟨⟨31695327420424980,[0, 9, 2, 1, 11, 6, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8815243669704312,[4, 0, 9, 8, 10, 1, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨31547022947798642,[8, 1, 6, 4, 12, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩]
def t15684 : CornerProof.Search := .done
def c15711 : Cut := ⟨15711,[(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(0,7074237752028440),(-6799241983428197,-6119317785085377),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f15711 : AnnotatedLeaf := [⟨⟨24204311930094251,[9, 2, 1, 8, 4, 12]⟩,.terminal⟩,⟨⟨14925501086229702,[4, 0, 6, 2, 1, 11, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨32927781021603982,[2, 7, 10, 1, 3, 8, 4, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩]
def t15711 : CornerProof.Search := .done
def c15750 : Cut := ⟨15750,[(63668139768255964,66026219018932111),(215764251436867428,219301370312881648),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(9518938776799473,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f15750 : AnnotatedLeaf := [⟨⟨38298884833843259,[0, 9, 7, 2, 8, 1, 11, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨30818440080138034,[0, 9, 2, 8, 10, 1, 11, 5, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2940269123946641,[0, 7, 2, 8, 10, 3, 11, 6, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩]
def t15750 : CornerProof.Search := .done
def c15752 : Cut := ⟨15752,[(63668139768255964,66026219018932111),(215764251436867428,219301370312881648),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f15752 : AnnotatedLeaf := [⟨⟨16900989570393052,[0, 9, 7, 8, 10, 3, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨3470182760171790,[8, 10, 1, 4, 0, 9, 7]⟩,(.rotate 3 .terminal)⟩,⟨⟨51686421707363092,[0, 9, 7, 2, 10, 11, 6]⟩,(.rotate 4 .terminal)⟩]
def t15752 : CornerProof.Search := .done
def c15755 : Cut := ⟨15755,[(63668139768255964,66026219018932111),(215764251436867428,219301370312881648),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(9518938776799473,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]⟩
def f15755 : AnnotatedLeaf := [⟨⟨17020066673075700,[0, 9, 7, 2, 8, 10, 3, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨40086173830272928,[0, 9, 7, 2, 8, 1, 11, 6, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨14951353534579306,[0, 9, 2, 8, 10, 3, 11, 5, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩]
def t15755 : CornerProof.Search := .done
def c15763 : Cut := ⟨15763,[(66026219018932111,70742377520284405),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-9291786398938147,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]⟩
def f15763 : AnnotatedLeaf := [⟨⟨21913407995247502,[0, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8973184260275790,[0, 9, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨41171001782404643,[0, 9, 2, 10, 11, 6, 12]⟩,(.rotate 3 .terminal)⟩]
def t15763 : CornerProof.Search := .done
def cuts : List Cut := [c15624,c15625,c15635,c15642,c15647,c15653,c15655,c15659,c15660,c15670,c15671,c15683,c15684,c15711,c15750,c15752,c15755,c15763]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f15624,t15624,c15624.box),(f15625,t15625,c15625.box),(f15635,t15635,c15635.box),(f15642,t15642,c15642.box),(f15647,t15647,c15647.box),(f15653,t15653,c15653.box),(f15655,t15655,c15655.box),(f15659,t15659,c15659.box),(f15660,t15660,c15660.box),(f15670,t15670,c15670.box),(f15671,t15671,c15671.box),(f15683,t15683,c15683.box),(f15684,t15684,c15684.box),(f15711,t15711,c15711.box),(f15750,t15750,c15750.box),(f15752,t15752,c15752.box),(f15755,t15755,c15755.box),(f15763,t15763,c15763.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check15624 : FifthStrict.CornerKernel.rawCheck f15624 t15624 c15624.box = true := check_of_batch batchCheckOK 0 rfl
theorem area15624 : StrictCut c15624 := physical c15624 f15624 t15624 check15624
theorem check15625 : FifthStrict.CornerKernel.rawCheck f15625 t15625 c15625.box = true := check_of_batch batchCheckOK 1 rfl
theorem area15625 : StrictCut c15625 := physical c15625 f15625 t15625 check15625
theorem check15635 : FifthStrict.CornerKernel.rawCheck f15635 t15635 c15635.box = true := check_of_batch batchCheckOK 2 rfl
theorem area15635 : StrictCut c15635 := physical c15635 f15635 t15635 check15635
theorem check15642 : FifthStrict.CornerKernel.rawCheck f15642 t15642 c15642.box = true := check_of_batch batchCheckOK 3 rfl
theorem area15642 : StrictCut c15642 := physical c15642 f15642 t15642 check15642
theorem check15647 : FifthStrict.CornerKernel.rawCheck f15647 t15647 c15647.box = true := check_of_batch batchCheckOK 4 rfl
theorem area15647 : StrictCut c15647 := physical c15647 f15647 t15647 check15647
theorem check15653 : FifthStrict.CornerKernel.rawCheck f15653 t15653 c15653.box = true := check_of_batch batchCheckOK 5 rfl
theorem area15653 : StrictCut c15653 := physical c15653 f15653 t15653 check15653
theorem check15655 : FifthStrict.CornerKernel.rawCheck f15655 t15655 c15655.box = true := check_of_batch batchCheckOK 6 rfl
theorem area15655 : StrictCut c15655 := physical c15655 f15655 t15655 check15655
theorem check15659 : FifthStrict.CornerKernel.rawCheck f15659 t15659 c15659.box = true := check_of_batch batchCheckOK 7 rfl
theorem area15659 : StrictCut c15659 := physical c15659 f15659 t15659 check15659
theorem check15660 : FifthStrict.CornerKernel.rawCheck f15660 t15660 c15660.box = true := check_of_batch batchCheckOK 8 rfl
theorem area15660 : StrictCut c15660 := physical c15660 f15660 t15660 check15660
theorem check15670 : FifthStrict.CornerKernel.rawCheck f15670 t15670 c15670.box = true := check_of_batch batchCheckOK 9 rfl
theorem area15670 : StrictCut c15670 := physical c15670 f15670 t15670 check15670
theorem check15671 : FifthStrict.CornerKernel.rawCheck f15671 t15671 c15671.box = true := check_of_batch batchCheckOK 10 rfl
theorem area15671 : StrictCut c15671 := physical c15671 f15671 t15671 check15671
theorem check15683 : FifthStrict.CornerKernel.rawCheck f15683 t15683 c15683.box = true := check_of_batch batchCheckOK 11 rfl
theorem area15683 : StrictCut c15683 := physical c15683 f15683 t15683 check15683
theorem check15684 : FifthStrict.CornerKernel.rawCheck f15684 t15684 c15684.box = true := check_of_batch batchCheckOK 12 rfl
theorem area15684 : StrictCut c15684 := physical c15684 f15684 t15684 check15684
theorem check15711 : FifthStrict.CornerKernel.rawCheck f15711 t15711 c15711.box = true := check_of_batch batchCheckOK 13 rfl
theorem area15711 : StrictCut c15711 := physical c15711 f15711 t15711 check15711
theorem check15750 : FifthStrict.CornerKernel.rawCheck f15750 t15750 c15750.box = true := check_of_batch batchCheckOK 14 rfl
theorem area15750 : StrictCut c15750 := physical c15750 f15750 t15750 check15750
theorem check15752 : FifthStrict.CornerKernel.rawCheck f15752 t15752 c15752.box = true := check_of_batch batchCheckOK 15 rfl
theorem area15752 : StrictCut c15752 := physical c15752 f15752 t15752 check15752
theorem check15755 : FifthStrict.CornerKernel.rawCheck f15755 t15755 c15755.box = true := check_of_batch batchCheckOK 16 rfl
theorem area15755 : StrictCut c15755 := physical c15755 f15755 t15755 check15755
theorem check15763 : FifthStrict.CornerKernel.rawCheck f15763 t15763 c15763.box = true := check_of_batch batchCheckOK 17 rfl
theorem area15763 : StrictCut c15763 := physical c15763 f15763 t15763 check15763
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area15624
  · exact area15625
  · exact area15635
  · exact area15642
  · exact area15647
  · exact area15653
  · exact area15655
  · exact area15659
  · exact area15660
  · exact area15670
  · exact area15671
  · exact area15683
  · exact area15684
  · exact area15711
  · exact area15750
  · exact area15752
  · exact area15755
  · exact area15763
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0281
