import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0055
def c7998 : Cut := ⟨7998,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-17678029156913310,-16998104958570491),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-6458161865649292,-4305441243766195)]⟩
def f7998 : AnnotatedLeaf := [⟨⟨13415714130977235,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨58641879906950700,[0, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t7998 : CornerProof.Search := .done
def c8000 : Cut := ⟨8000,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-17678029156913310,-16998104958570491),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f8000 : AnnotatedLeaf := [⟨⟨38249440930427066,[4, 0, 9, 6, 2, 7, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 7 true) .terminal .terminal))⟩,⟨⟨33808153107500869,[2, 7, 10, 1, 8, 4, 0, 9, 6]⟩,(.rotate 6 .terminal)⟩]
def t8000 : CornerProof.Search := .done
def c8002 : Cut := ⟨8002,[(66026219018932111,70742377520284405),(343100530973379353,343984810692382908),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]⟩
def f8002 : AnnotatedLeaf := [⟨⟨1892991546189177,[12, 0, 9, 6, 2, 1, 5]⟩,(.rotate 4 .terminal)⟩,⟨⟨70164602491738758,[9, 6, 2, 7, 1, 5, 12, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t8002 : CornerProof.Search := .done
def c8026 : Cut := ⟨8026,[(70742377520284405,73100456770960552),(345753370130390018,346195509989891795),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-9418152720738551),(-4079545190056918,-3399620991714099),(-3229080932824647,-2152720621883098)]⟩
def f8026 : AnnotatedLeaf := [⟨⟨47011561210975584,[6, 2, 7, 10, 1, 8, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩,⟨⟨25046032826952351,[0, 9, 6, 2, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t8026 : CornerProof.Search := .done
def c8032 : Cut := ⟨8032,[(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f8032 : AnnotatedLeaf := [⟨⟨57260534171918959,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨14797059866008976,[6, 2, 7, 10, 1, 3, 12, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩]
def t8032 : CornerProof.Search := .done
def c8034 : Cut := ⟨8034,[(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647)]⟩
def f8034 : AnnotatedLeaf := [⟨⟨47011561210975584,[6, 2, 7, 10, 1, 8, 4, 0, 9]⟩,.terminal⟩,⟨⟨25046032826952351,[0, 9, 6, 2, 10, 1, 8, 4]⟩,.terminal⟩]
def t8034 : CornerProof.Search := .done
def c8043 : Cut := ⟨8043,[(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]⟩
def f8043 : AnnotatedLeaf := [⟨⟨47011561210975584,[6, 2, 7, 10, 1, 8, 4, 0, 9]⟩,.terminal⟩,⟨⟨25046032826952351,[0, 9, 6, 2, 10, 1, 8, 4]⟩,.terminal⟩]
def t8043 : CornerProof.Search := .done
def c8055 : Cut := ⟨8055,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(0,3537118876014220),(-14278408165199213,-13598483966856393),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-5439393586742557,-4079545190056918),(-2152720621883098,-648797929806218)]⟩
def f8055 : AnnotatedLeaf := [⟨⟨41866516987155252,[6, 2, 7, 10, 1, 3, 12, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨30191077050772683,[2, 10, 1, 8, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩]
def t8055 : CornerProof.Search := .done
def c8089 : Cut := ⟨8089,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f8089 : AnnotatedLeaf := [⟨⟨14689801200534798,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨57367792837393137,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t8089 : CornerProof.Search := .done
def c8093 : Cut := ⟨8093,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f8093 : AnnotatedLeaf := [⟨⟨14689801200534798,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.rotate 4 .terminal)⟩,⟨⟨57367792837393137,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t8093 : CornerProof.Search := .done
def c8111 : Cut := ⟨8111,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-15638256561884852,-14958332363542032),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f8111 : AnnotatedLeaf := [⟨⟨14689801200534798,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨57367792837393137,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t8111 : CornerProof.Search := .done
def c8112 : Cut := ⟨8112,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-15638256561884852,-14958332363542032),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f8112 : AnnotatedLeaf := [⟨⟨14689801200534798,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨57367792837393137,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t8112 : CornerProof.Search := .done
def c8113 : Cut := ⟨8113,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-15638256561884852,-14958332363542032),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f8113 : AnnotatedLeaf := [⟨⟨14689801200534798,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.rotate 4 .terminal)⟩,⟨⟨57367792837393137,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t8113 : CornerProof.Search := .done
def c8114 : Cut := ⟨8114,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-15638256561884852,-14958332363542032),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f8114 : AnnotatedLeaf := [⟨⟨14689801200534798,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.rotate 4 .terminal)⟩,⟨⟨57367792837393137,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t8114 : CornerProof.Search := .done
def c8118 : Cut := ⟨8118,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-14278408165199213,-13598483966856393),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f8118 : AnnotatedLeaf := [⟨⟨69305169477978165,[6, 2, 7, 10, 1, 11, 8, 4, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨2752424559949770,[0, 6, 2, 10, 1, 8, 4]⟩,.terminal⟩]
def t8118 : CornerProof.Search := .done
def c8120 : Cut := ⟨8120,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-13598483966856393,-12918559768513574),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f8120 : AnnotatedLeaf := [⟨⟨22174005991554517,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 3 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨49883588046373418,[9, 6, 2, 7, 1, 8, 5, 4, 0]⟩,(.rotate 8 .terminal)⟩]
def t8120 : CornerProof.Search := .done
def c8121 : Cut := ⟨8121,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-13598483966856393,-12918559768513574),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f8121 : AnnotatedLeaf := [⟨⟨62336983313210073,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9720610724717862,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t8121 : CornerProof.Search := .done
def c8122 : Cut := ⟨8122,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-13598483966856393,-12918559768513574),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f8122 : AnnotatedLeaf := [⟨⟨69304630271001979,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2752963766925956,[0, 6, 2, 7, 10, 1, 8, 4]⟩,.terminal⟩]
def t8122 : CornerProof.Search := .done
def cuts : List Cut := [c7998,c8000,c8002,c8026,c8032,c8034,c8043,c8055,c8089,c8093,c8111,c8112,c8113,c8114,c8118,c8120,c8121,c8122]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f7998,t7998,c7998.box),(f8000,t8000,c8000.box),(f8002,t8002,c8002.box),(f8026,t8026,c8026.box),(f8032,t8032,c8032.box),(f8034,t8034,c8034.box),(f8043,t8043,c8043.box),(f8055,t8055,c8055.box),(f8089,t8089,c8089.box),(f8093,t8093,c8093.box),(f8111,t8111,c8111.box),(f8112,t8112,c8112.box),(f8113,t8113,c8113.box),(f8114,t8114,c8114.box),(f8118,t8118,c8118.box),(f8120,t8120,c8120.box),(f8121,t8121,c8121.box),(f8122,t8122,c8122.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check7998 : FifthStrict.CornerKernel.rawCheck f7998 t7998 c7998.box = true := check_of_batch batchCheckOK 0 rfl
theorem area7998 : StrictCut c7998 := physical c7998 f7998 t7998 check7998
theorem check8000 : FifthStrict.CornerKernel.rawCheck f8000 t8000 c8000.box = true := check_of_batch batchCheckOK 1 rfl
theorem area8000 : StrictCut c8000 := physical c8000 f8000 t8000 check8000
theorem check8002 : FifthStrict.CornerKernel.rawCheck f8002 t8002 c8002.box = true := check_of_batch batchCheckOK 2 rfl
theorem area8002 : StrictCut c8002 := physical c8002 f8002 t8002 check8002
theorem check8026 : FifthStrict.CornerKernel.rawCheck f8026 t8026 c8026.box = true := check_of_batch batchCheckOK 3 rfl
theorem area8026 : StrictCut c8026 := physical c8026 f8026 t8026 check8026
theorem check8032 : FifthStrict.CornerKernel.rawCheck f8032 t8032 c8032.box = true := check_of_batch batchCheckOK 4 rfl
theorem area8032 : StrictCut c8032 := physical c8032 f8032 t8032 check8032
theorem check8034 : FifthStrict.CornerKernel.rawCheck f8034 t8034 c8034.box = true := check_of_batch batchCheckOK 5 rfl
theorem area8034 : StrictCut c8034 := physical c8034 f8034 t8034 check8034
theorem check8043 : FifthStrict.CornerKernel.rawCheck f8043 t8043 c8043.box = true := check_of_batch batchCheckOK 6 rfl
theorem area8043 : StrictCut c8043 := physical c8043 f8043 t8043 check8043
theorem check8055 : FifthStrict.CornerKernel.rawCheck f8055 t8055 c8055.box = true := check_of_batch batchCheckOK 7 rfl
theorem area8055 : StrictCut c8055 := physical c8055 f8055 t8055 check8055
theorem check8089 : FifthStrict.CornerKernel.rawCheck f8089 t8089 c8089.box = true := check_of_batch batchCheckOK 8 rfl
theorem area8089 : StrictCut c8089 := physical c8089 f8089 t8089 check8089
theorem check8093 : FifthStrict.CornerKernel.rawCheck f8093 t8093 c8093.box = true := check_of_batch batchCheckOK 9 rfl
theorem area8093 : StrictCut c8093 := physical c8093 f8093 t8093 check8093
theorem check8111 : FifthStrict.CornerKernel.rawCheck f8111 t8111 c8111.box = true := check_of_batch batchCheckOK 10 rfl
theorem area8111 : StrictCut c8111 := physical c8111 f8111 t8111 check8111
theorem check8112 : FifthStrict.CornerKernel.rawCheck f8112 t8112 c8112.box = true := check_of_batch batchCheckOK 11 rfl
theorem area8112 : StrictCut c8112 := physical c8112 f8112 t8112 check8112
theorem check8113 : FifthStrict.CornerKernel.rawCheck f8113 t8113 c8113.box = true := check_of_batch batchCheckOK 12 rfl
theorem area8113 : StrictCut c8113 := physical c8113 f8113 t8113 check8113
theorem check8114 : FifthStrict.CornerKernel.rawCheck f8114 t8114 c8114.box = true := check_of_batch batchCheckOK 13 rfl
theorem area8114 : StrictCut c8114 := physical c8114 f8114 t8114 check8114
theorem check8118 : FifthStrict.CornerKernel.rawCheck f8118 t8118 c8118.box = true := check_of_batch batchCheckOK 14 rfl
theorem area8118 : StrictCut c8118 := physical c8118 f8118 t8118 check8118
theorem check8120 : FifthStrict.CornerKernel.rawCheck f8120 t8120 c8120.box = true := check_of_batch batchCheckOK 15 rfl
theorem area8120 : StrictCut c8120 := physical c8120 f8120 t8120 check8120
theorem check8121 : FifthStrict.CornerKernel.rawCheck f8121 t8121 c8121.box = true := check_of_batch batchCheckOK 16 rfl
theorem area8121 : StrictCut c8121 := physical c8121 f8121 t8121 check8121
theorem check8122 : FifthStrict.CornerKernel.rawCheck f8122 t8122 c8122.box = true := check_of_batch batchCheckOK 17 rfl
theorem area8122 : StrictCut c8122 := physical c8122 f8122 t8122 check8122
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area7998
  · exact area8000
  · exact area8002
  · exact area8026
  · exact area8032
  · exact area8034
  · exact area8043
  · exact area8055
  · exact area8089
  · exact area8093
  · exact area8111
  · exact area8112
  · exact area8113
  · exact area8114
  · exact area8118
  · exact area8120
  · exact area8121
  · exact area8122
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0055
