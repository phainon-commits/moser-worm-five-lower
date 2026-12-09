import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0289
def c28367 : Cut := ⟨28367,[(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(-6458161865649292,-5381801554707744),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f28367 : AnnotatedLeaf := [⟨⟨24610512573857173,[0, 9, 6, 2, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨23585102529309771,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨23861978934760991,[2, 7, 10, 1, 11, 4, 0, 9, 6]⟩,(.cut 1 5 true (.side 10 true) .terminal (.cut 2 5 true (.side 6 true) .terminal .terminal))⟩]
def t28367 : CornerProof.Search := (.branch (2,3) (.branch (1,0) .done .done) .done)
def c28444 : Cut := ⟨28444,[(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(0,7074237752028440),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-13598483966856393,-10878787173485114),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f28444 : AnnotatedLeaf := [⟨⟨44098415069827976,[0, 6, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨7227613391200586,[0, 6, 2, 1, 5, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20731565576899372,[0, 6, 2, 7, 1, 5, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t28444 : CornerProof.Search := (.branch (0,3) .done (.branch (1,0) .done .done))
def c28654 : Cut := ⟨28654,[(9432317002704587,11790396253380733),(431528502873734856,452751216129820178),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(8610882487532388,10763603109415485),(-19037877553598949,-13598483966856393),(10763603109415485,14856980295079939),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]⟩
def f28654 : AnnotatedLeaf := [⟨⟨2957167566497258,[8, 12, 0, 2, 6, 1, 11]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨17066768730001223,[4, 12, 0, 2, 6, 1, 11]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨52033657741429454,[8, 0, 2, 6, 10, 1, 11, 7]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩]
def t28654 : CornerProof.Search := (.branch (1,0) (.branch (1,3) .done .done) .done)
def c28668 : Cut := ⟨28668,[(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,-994832907895156),(-2719696793371279,0),(0,2152720621883097)]⟩
def f28668 : AnnotatedLeaf := [⟨⟨38028677935457879,[0, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9052860782988540,[0, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨24976055319481516,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t28668 : CornerProof.Search := (.branch (2,1) (.branch (2,3) .done .done) .done)
def c28686 : Cut := ⟨28686,[(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,0)]⟩
def f28686 : AnnotatedLeaf := [⟨⟨26727144998653307,[4, 2, 7, 1, 11]⟩,.terminal⟩,⟨⟨9757657407310206,[4, 9, 2, 7, 10, 1]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨35572791631964422,[2, 7, 10, 1, 8, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t28686 : CornerProof.Search := (.branch (1,0) (.branch (0,0) .done .done) .done)
def c28825 : Cut := ⟨28825,[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,14148475504056880),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-1359848396685640,-679924198342820),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]⟩
def f28825 : AnnotatedLeaf := [⟨⟨22736431676658041,[0, 9, 6, 2, 10, 1, 3, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨7657447539760597,[0, 9, 6, 2, 1, 11, 3, 8, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨41663714821509296,[0, 6, 2, 1, 11, 3, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩]
def t28825 : CornerProof.Search := (.branch (0,0) (.branch (0,3) .done .done) .done)
def c28826 : Cut := ⟨28826,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(0,14148475504056880),(2719696793371278,4079545190056917),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]⟩
def f28826 : AnnotatedLeaf := [⟨⟨39389111292331603,[0, 6, 2, 1, 3, 8, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨9546746261166325,[6, 2, 1, 3, 8, 4, 0]⟩,.terminal⟩,⟨⟨23121736484430006,[0, 6, 2, 1, 3, 4, 5]⟩,(.rotate 1 .terminal)⟩]
def t28826 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) .done .done))
def c28842 : Cut := ⟨28842,[(64847179393594037,66026219018932111),(339563412097365133,341331971535372243),(0,10611356628042660),(16318180760227669,19037877553598947),(-7534522176590841,-6458161865649292),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f28842 : AnnotatedLeaf := [⟨⟨4414371789537240,[0, 6, 2, 7, 10, 3, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13150044194885264,[0, 9, 2, 7, 10, 11, 4, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨54493178053505430,[0, 9, 6, 2, 7, 10, 3, 4, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩]
def t28842 : CornerProof.Search := (.branch (0,1) (.branch (0,0) .done .done) .done)
def cuts : List Cut := [c28367,c28444,c28654,c28668,c28686,c28825,c28826,c28842]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f28367,t28367,c28367.box),(f28444,t28444,c28444.box),(f28654,t28654,c28654.box),(f28668,t28668,c28668.box),(f28686,t28686,c28686.box),(f28825,t28825,c28825.box),(f28826,t28826,c28826.box),(f28842,t28842,c28842.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check28367 : FifthStrict.CornerKernel.rawCheck f28367 t28367 c28367.box = true := check_of_batch batchCheckOK 0 rfl
theorem area28367 : StrictCut c28367 := physical c28367 f28367 t28367 check28367
theorem check28444 : FifthStrict.CornerKernel.rawCheck f28444 t28444 c28444.box = true := check_of_batch batchCheckOK 1 rfl
theorem area28444 : StrictCut c28444 := physical c28444 f28444 t28444 check28444
theorem check28654 : FifthStrict.CornerKernel.rawCheck f28654 t28654 c28654.box = true := check_of_batch batchCheckOK 2 rfl
theorem area28654 : StrictCut c28654 := physical c28654 f28654 t28654 check28654
theorem check28668 : FifthStrict.CornerKernel.rawCheck f28668 t28668 c28668.box = true := check_of_batch batchCheckOK 3 rfl
theorem area28668 : StrictCut c28668 := physical c28668 f28668 t28668 check28668
theorem check28686 : FifthStrict.CornerKernel.rawCheck f28686 t28686 c28686.box = true := check_of_batch batchCheckOK 4 rfl
theorem area28686 : StrictCut c28686 := physical c28686 f28686 t28686 check28686
theorem check28825 : FifthStrict.CornerKernel.rawCheck f28825 t28825 c28825.box = true := check_of_batch batchCheckOK 5 rfl
theorem area28825 : StrictCut c28825 := physical c28825 f28825 t28825 check28825
theorem check28826 : FifthStrict.CornerKernel.rawCheck f28826 t28826 c28826.box = true := check_of_batch batchCheckOK 6 rfl
theorem area28826 : StrictCut c28826 := physical c28826 f28826 t28826 check28826
theorem check28842 : FifthStrict.CornerKernel.rawCheck f28842 t28842 c28842.box = true := check_of_batch batchCheckOK 7 rfl
theorem area28842 : StrictCut c28842 := physical c28842 f28842 t28842 check28842
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area28367
  · exact area28444
  · exact area28654
  · exact area28668
  · exact area28686
  · exact area28825
  · exact area28826
  · exact area28842
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0289
