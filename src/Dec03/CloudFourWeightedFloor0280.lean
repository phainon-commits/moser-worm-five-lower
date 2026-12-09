import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0280
def c15531 : Cut := ⟨15531,[(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-7534522176590841,-6996342021120067),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]⟩
def f15531 : AnnotatedLeaf := [⟨⟨6964884341694085,[2, 12, 1, 7, 0, 11]⟩,(.rotate 3 .terminal)⟩,⟨⟨16887373927711616,[5, 12, 3, 7, 0, 11]⟩,(.rotate 3 .terminal)⟩,⟨⟨48205335768522234,[0, 5, 1, 7, 10]⟩,.terminal⟩]
def t15531 : CornerProof.Search := .done
def c15559 : Cut := ⟨15559,[(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f15559 : AnnotatedLeaf := [⟨⟨600129294044279,[5, 1, 3, 7, 0, 9, 2]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨12026985086629991,[5, 10, 1, 3, 7, 0, 2]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨59430479657253664,[0, 9, 5, 10, 1, 3, 7, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩]
def t15559 : CornerProof.Search := .done
def c15561 : Cut := ⟨15561,[(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-9687242798473938,-9149062643003164),(4079545190056917,5439393586742556),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f15561 : AnnotatedLeaf := [⟨⟨33940860243287094,[0, 9, 8, 2, 10, 3, 1, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨1219031538109509,[0, 9, 8, 5, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨36897702256531331,[0, 9, 5, 1, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩]
def t15561 : CornerProof.Search := .done
def c15564 : Cut := ⟨15564,[(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-6189071787913905),(0,2719696793371278),(-10225422953944712,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f15564 : AnnotatedLeaf := [⟨⟨26808577573905945,[0, 9, 5, 10, 1, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨17184700350131517,[0, 9, 5, 1, 3, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨28064316113890472,[0, 8, 5, 10, 1, 3, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩]
def t15564 : CornerProof.Search := .done
def c15568 : Cut := ⟨15568,[(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f15568 : AnnotatedLeaf := [⟨⟨17639864086792835,[0, 9, 5, 10, 1, 3, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨27307700612603017,[0, 9, 5, 1, 11, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨27110029338532083,[0, 8, 5, 10, 11, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩]
def t15568 : CornerProof.Search := .done
def c15571 : Cut := ⟨15571,[(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f15571 : AnnotatedLeaf := [⟨⟨14808036342059216,[5, 10, 1, 11, 4, 0, 9, 8]⟩,(.rotate 4 .terminal)⟩,⟨⟨29525694158475607,[0, 5, 1, 11, 7, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨27723863537393111,[5, 10, 1, 3, 7, 0, 9, 2]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩]
def t15571 : CornerProof.Search := .done
def c15585 : Cut := ⟨15585,[(66026219018932111,75458536021636699),(155633230544625685,162707468296654125),(0,7074237752028440),(-19037877553598949,-17678029156913310),(-10763603109415486,-8610882487532389),(-17678029156913310,-16318180760227671),(-16145404664123229,-15069044353181680),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f15585 : AnnotatedLeaf := [⟨⟨303115745697690,[4, 7, 8, 10, 1, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨20402350354468362,[4, 9, 8, 5, 10, 1]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨51352127937761882,[8, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 10 true) (.cut 0 4 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t15585 : CornerProof.Search := .done
def c15588 : Cut := ⟨15588,[(66026219018932111,75458536021636699),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-17678029156913310,-16318180760227671),(-16145404664123229,-15069044353181680),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]⟩
def f15588 : AnnotatedLeaf := [⟨⟨303115745697690,[4, 7, 8, 10, 1, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨20402350354468362,[4, 9, 8, 5, 10, 1]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨51352127937761882,[8, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t15588 : CornerProof.Search := .done
def c15590 : Cut := ⟨15590,[(66026219018932111,75458536021636699),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(-10763603109415486,-8610882487532389),(-17678029156913310,-16318180760227671),(-16145404664123229,-15069044353181680),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]⟩
def f15590 : AnnotatedLeaf := [⟨⟨33185533341320659,[4, 9, 8, 10, 1]⟩,.terminal⟩,⟨⟨4580371085095197,[8, 2, 10, 1, 6, 0, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨34291689611512079,[8, 2, 1, 11, 6, 0, 9]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩]
def t15590 : CornerProof.Search := .done
def c15592 : Cut := ⟨15592,[(66026219018932111,75458536021636699),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(-10763603109415486,-8610882487532389),(-17678029156913310,-16318180760227671),(-16145404664123229,-15069044353181680),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]⟩
def f15592 : AnnotatedLeaf := [⟨⟨303115745697690,[4, 7, 8, 10, 1, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨20402350354468362,[4, 9, 8, 5, 10, 1]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨51352127937761882,[8, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 10 true) (.cut 0 4 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t15592 : CornerProof.Search := .done
def c15607 : Cut := ⟨15607,[(0,2358079250676146),(123799160660497704,124683440379501259),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(8072702332061613,8610882487532388),(-12238635570170754,-10878787173485114),(9149062643003162,9687242798473936),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]⟩
def f15607 : AnnotatedLeaf := [⟨⟨29263005143465697,[0, 2, 8, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨12450586966224215,[0, 2, 8, 5, 1, 11, 6, 4, 7]⟩,(.rotate 8 .terminal)⟩,⟨⟨30344001928238022,[0, 2, 8, 3, 10, 1, 11, 6, 4, 7]⟩,(.rotate 9 .terminal)⟩]
def t15607 : CornerProof.Search := .done
def c15608 : Cut := ⟨15608,[(0,2358079250676146),(123799160660497704,124683440379501259),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(8072702332061613,8610882487532388),(-12238635570170754,-10878787173485114),(9149062643003162,9687242798473936),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]⟩
def f15608 : AnnotatedLeaf := [⟨⟨29263005143465697,[0, 2, 8, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨12450586966224215,[0, 2, 8, 5, 1, 11, 6, 4, 7]⟩,(.rotate 8 .terminal)⟩,⟨⟨30344001928238022,[0, 2, 8, 3, 10, 1, 11, 6, 4, 7]⟩,(.rotate 9 .terminal)⟩]
def t15608 : CornerProof.Search := .done
def c15609 : Cut := ⟨15609,[(0,2358079250676146),(123799160660497704,124683440379501259),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(8072702332061613,8610882487532388),(-12238635570170754,-10878787173485114),(9149062643003162,9687242798473936),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194)]⟩
def f15609 : AnnotatedLeaf := [⟨⟨29263005143465697,[0, 2, 8, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨12450586966224215,[0, 2, 8, 5, 1, 11, 6, 4, 7]⟩,(.rotate 8 .terminal)⟩,⟨⟨30344001928238022,[0, 2, 8, 3, 10, 1, 11, 6, 4, 7]⟩,(.rotate 9 .terminal)⟩]
def t15609 : CornerProof.Search := .done
def c15615 : Cut := ⟨15615,[(0,2358079250676146),(123799160660497704,124683440379501259),(10611356628042660,14148475504056880),(-12238635570170754,-10878787173485114),(8072702332061613,8610882487532388),(-12238635570170754,-10878787173485114),(9149062643003162,9687242798473936),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]⟩
def f15615 : AnnotatedLeaf := [⟨⟨17988710175391534,[0, 9, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨2168520976589648,[7, 0, 9, 10, 1, 6, 4]⟩,.terminal⟩,⟨⟨51900362885946752,[9, 8, 5, 10, 1, 11, 6, 4, 7, 0]⟩,(.rotate 8 .terminal)⟩]
def t15615 : CornerProof.Search := .done
def c15617 : Cut := ⟨15617,[(0,2358079250676146),(123799160660497704,125567720098504814),(0,3537118876014220),(-16318180760227671,-15638256561884852),(8072702332061613,8341792409797000),(-16318180760227671,-14958332363542032),(9552697759606242,9687242798473936),(-5439393586742557,-4079545190056918),(3396411636547641,4305441243766194)]⟩
def f15617 : AnnotatedLeaf := [⟨⟨29263005143465697,[0, 2, 8, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨12450586966224215,[0, 2, 8, 5, 1, 11, 6, 4, 7]⟩,.terminal⟩,⟨⟨30344001928238022,[0, 2, 8, 3, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩]
def t15617 : CornerProof.Search := .done
def c15619 : Cut := ⟨15619,[(0,2358079250676146),(123799160660497704,125567720098504814),(0,3537118876014220),(-16318180760227671,-15638256561884852),(8072702332061613,8610882487532388),(-14958332363542032,-13598483966856393),(9149062643003162,9687242798473936),(-4079545190056918,-2719696793371279),(2581921592706849,4305441243766194)]⟩
def f15619 : AnnotatedLeaf := [⟨⟨29263005143465697,[0, 2, 8, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨12450586966224215,[0, 2, 8, 5, 1, 11, 6, 4, 7]⟩,.terminal⟩,⟨⟨30344001928238022,[0, 2, 8, 3, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t15619 : CornerProof.Search := .done
def c15620 : Cut := ⟨15620,[(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(8072702332061613,8610882487532388),(-16318180760227671,-14958332363542032),(9149062643003162,9687242798473936),(-5439393586742557,-4079545190056918),(421174475423867,2152720621883097)]⟩
def f15620 : AnnotatedLeaf := [⟨⟨29263005143465697,[0, 2, 8, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨12450586966224215,[0, 2, 8, 5, 1, 11, 6, 4, 7]⟩,.terminal⟩,⟨⟨30344001928238022,[0, 2, 8, 3, 10, 1, 11, 6, 4, 7]⟩,(.rotate 9 .terminal)⟩]
def t15620 : CornerProof.Search := .done
def c15621 : Cut := ⟨15621,[(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(8072702332061613,8610882487532388),(-16318180760227671,-14958332363542032),(9149062643003162,9687242798473936),(-5439393586742557,-4079545190056918),(2152720621883097,4193621548762198)]⟩
def f15621 : AnnotatedLeaf := [⟨⟨11498108947141909,[9, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨10416976981242037,[7, 0, 2, 8, 3, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨50142508109543988,[9, 2, 8, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 7 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t15621 : CornerProof.Search := .done
def cuts : List Cut := [c15531,c15559,c15561,c15564,c15568,c15571,c15585,c15588,c15590,c15592,c15607,c15608,c15609,c15615,c15617,c15619,c15620,c15621]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f15531,t15531,c15531.box),(f15559,t15559,c15559.box),(f15561,t15561,c15561.box),(f15564,t15564,c15564.box),(f15568,t15568,c15568.box),(f15571,t15571,c15571.box),(f15585,t15585,c15585.box),(f15588,t15588,c15588.box),(f15590,t15590,c15590.box),(f15592,t15592,c15592.box),(f15607,t15607,c15607.box),(f15608,t15608,c15608.box),(f15609,t15609,c15609.box),(f15615,t15615,c15615.box),(f15617,t15617,c15617.box),(f15619,t15619,c15619.box),(f15620,t15620,c15620.box),(f15621,t15621,c15621.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check15531 : FifthStrict.CornerKernel.rawCheck f15531 t15531 c15531.box = true := check_of_batch batchCheckOK 0 rfl
theorem area15531 : StrictCut c15531 := physical c15531 f15531 t15531 check15531
theorem check15559 : FifthStrict.CornerKernel.rawCheck f15559 t15559 c15559.box = true := check_of_batch batchCheckOK 1 rfl
theorem area15559 : StrictCut c15559 := physical c15559 f15559 t15559 check15559
theorem check15561 : FifthStrict.CornerKernel.rawCheck f15561 t15561 c15561.box = true := check_of_batch batchCheckOK 2 rfl
theorem area15561 : StrictCut c15561 := physical c15561 f15561 t15561 check15561
theorem check15564 : FifthStrict.CornerKernel.rawCheck f15564 t15564 c15564.box = true := check_of_batch batchCheckOK 3 rfl
theorem area15564 : StrictCut c15564 := physical c15564 f15564 t15564 check15564
theorem check15568 : FifthStrict.CornerKernel.rawCheck f15568 t15568 c15568.box = true := check_of_batch batchCheckOK 4 rfl
theorem area15568 : StrictCut c15568 := physical c15568 f15568 t15568 check15568
theorem check15571 : FifthStrict.CornerKernel.rawCheck f15571 t15571 c15571.box = true := check_of_batch batchCheckOK 5 rfl
theorem area15571 : StrictCut c15571 := physical c15571 f15571 t15571 check15571
theorem check15585 : FifthStrict.CornerKernel.rawCheck f15585 t15585 c15585.box = true := check_of_batch batchCheckOK 6 rfl
theorem area15585 : StrictCut c15585 := physical c15585 f15585 t15585 check15585
theorem check15588 : FifthStrict.CornerKernel.rawCheck f15588 t15588 c15588.box = true := check_of_batch batchCheckOK 7 rfl
theorem area15588 : StrictCut c15588 := physical c15588 f15588 t15588 check15588
theorem check15590 : FifthStrict.CornerKernel.rawCheck f15590 t15590 c15590.box = true := check_of_batch batchCheckOK 8 rfl
theorem area15590 : StrictCut c15590 := physical c15590 f15590 t15590 check15590
theorem check15592 : FifthStrict.CornerKernel.rawCheck f15592 t15592 c15592.box = true := check_of_batch batchCheckOK 9 rfl
theorem area15592 : StrictCut c15592 := physical c15592 f15592 t15592 check15592
theorem check15607 : FifthStrict.CornerKernel.rawCheck f15607 t15607 c15607.box = true := check_of_batch batchCheckOK 10 rfl
theorem area15607 : StrictCut c15607 := physical c15607 f15607 t15607 check15607
theorem check15608 : FifthStrict.CornerKernel.rawCheck f15608 t15608 c15608.box = true := check_of_batch batchCheckOK 11 rfl
theorem area15608 : StrictCut c15608 := physical c15608 f15608 t15608 check15608
theorem check15609 : FifthStrict.CornerKernel.rawCheck f15609 t15609 c15609.box = true := check_of_batch batchCheckOK 12 rfl
theorem area15609 : StrictCut c15609 := physical c15609 f15609 t15609 check15609
theorem check15615 : FifthStrict.CornerKernel.rawCheck f15615 t15615 c15615.box = true := check_of_batch batchCheckOK 13 rfl
theorem area15615 : StrictCut c15615 := physical c15615 f15615 t15615 check15615
theorem check15617 : FifthStrict.CornerKernel.rawCheck f15617 t15617 c15617.box = true := check_of_batch batchCheckOK 14 rfl
theorem area15617 : StrictCut c15617 := physical c15617 f15617 t15617 check15617
theorem check15619 : FifthStrict.CornerKernel.rawCheck f15619 t15619 c15619.box = true := check_of_batch batchCheckOK 15 rfl
theorem area15619 : StrictCut c15619 := physical c15619 f15619 t15619 check15619
theorem check15620 : FifthStrict.CornerKernel.rawCheck f15620 t15620 c15620.box = true := check_of_batch batchCheckOK 16 rfl
theorem area15620 : StrictCut c15620 := physical c15620 f15620 t15620 check15620
theorem check15621 : FifthStrict.CornerKernel.rawCheck f15621 t15621 c15621.box = true := check_of_batch batchCheckOK 17 rfl
theorem area15621 : StrictCut c15621 := physical c15621 f15621 t15621 check15621
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area15531
  · exact area15559
  · exact area15561
  · exact area15564
  · exact area15568
  · exact area15571
  · exact area15585
  · exact area15588
  · exact area15590
  · exact area15592
  · exact area15607
  · exact area15608
  · exact area15609
  · exact area15615
  · exact area15617
  · exact area15619
  · exact area15620
  · exact area15621
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0280
