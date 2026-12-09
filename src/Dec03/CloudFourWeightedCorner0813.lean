import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0813
def c11659 : Cut := ⟨11659,[(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-12916323731298583,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f11659 : AnnotatedLeaf := [⟨⟨18886024263500571,[0, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨2086803850153479,[0, 9, 6, 2, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨51084765924273885,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t11659 : CornerProof.Search := (.branch (1,3) (.branch (0,3) .done (.branch (1,0) .done (.branch (2,0) (.branch (0,0) .done .done) .done))) .done)
def c11813 : Cut := ⟨11813,[(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-12918559768513574,-12238635570170754),(6458161865649291,7534522176590839),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f11813 : AnnotatedLeaf := [⟨⟨9878370306455175,[7, 0, 2, 3, 10, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨23241321273004455,[9, 2, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨38937902458468304,[0, 2, 8, 5, 1, 11, 6, 4, 7]⟩,.terminal⟩]
def t11813 : CornerProof.Search := (.branch (2,1) (.branch (2,0) (.branch (2,3) (.branch (0,3) (.branch (0,1) .done .done) .done) .done) .done) .done)
def c12247 : Cut := ⟨12247,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f12247 : AnnotatedLeaf := [⟨⟨12142007249427823,[0, 9, 6, 2, 7, 10, 1, 12, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨23624382637068600,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨36291204151431511,[2, 7, 1, 11, 8, 5, 4, 0, 9, 6]⟩,(.rotate 1 .terminal)⟩]
def t12247 : CornerProof.Search := (.branch (2,0) .done (.branch (0,3) (.branch (1,3) .done (.branch (1,1) .done (.branch (1,0) .done .done))) .done))
def c12498 : Cut := ⟨12498,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,212227132560853208),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-12916323731298583,-8610882487532389)]⟩
def f12498 : AnnotatedLeaf := [⟨⟨37717005494583372,[11, 5, 9, 1, 7, 4]⟩,(.cut 1 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13437056365352171,[0, 2, 5, 9, 1, 7, 10]⟩,(.cut 3 5 true (.side 1 true) .terminal (.cut 1 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨20903532177992392,[0, 5, 1, 7, 10]⟩,.terminal⟩]
def t12498 : CornerProof.Search := (.branch (0,3) .done (.branch (0,1) (.branch (0,0) .done (.branch (1,0) .done (.branch (2,0) .done .done))) .done))
def c12603 : Cut := ⟨12603,[(56593902016227524,66026219018932111),(206921454246831877,208690013684838987),(0,7074237752028440),(8159090380113834,10878787173485113),(-6078715942932788,-4305441243766195),(-2039772595028460,-1359848396685640),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-4125208627830708,0)]⟩
def f12603 : AnnotatedLeaf := [⟨⟨27474254418654796,[0, 7, 2, 1, 3, 6]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨26545575137887664,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨18037764481385474,[0, 7, 2, 1, 4]⟩,.terminal⟩]
def t12603 : CornerProof.Search := (.branch (0,0) (.branch (1,0) .done (.branch (0,2) (.branch (1,3) (.branch (0,3) .done .done) .done) .done)) .done)
def c12604 : Cut := ⟨12604,[(56593902016227524,66026219018932111),(206921454246831877,208690013684838987),(0,7074237752028440),(8159090380113834,10878787173485113),(-6078681355287650,-4305441243766195),(-2039772595028460,-1359848396685640),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-4305441243766195,0)]⟩
def f12604 : AnnotatedLeaf := [⟨⟨27474254418654796,[0, 7, 2, 1, 3, 6]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨26545575137887664,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨18037764481385474,[0, 7, 2, 1, 4]⟩,.terminal⟩]
def t12604 : CornerProof.Search := (.branch (0,0) (.branch (1,0) .done (.branch (0,2) (.branch (1,3) (.branch (0,3) .done .done) .done) .done)) .done)
def c12755 : Cut := ⟨12755,[(66026219018932111,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-8610882487532389,-6458161865649292),(-17678029156913310,-16318180760227671),(-11839963420357035,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]⟩
def f12755 : AnnotatedLeaf := [⟨⟨20652589228854705,[4, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨24628877003547979,[4, 9, 6, 2, 7, 10, 1, 11, 3]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨26776127805525251,[4, 9, 6, 2, 7, 1, 11, 8]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩]
def t12755 : CornerProof.Search := (.branch (0,1) (.branch (0,3) .done (.branch (2,3) (.branch (1,1) .done (.branch (2,1) .done .done)) .done)) .done)
def c12904 : Cut := ⟨12904,[(66026219018932111,68384298269608258),(341331971535372243,343100530973379353),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-6458161865649292,-5381801554707744),(-13598483966856393,-12238635570170754),(-7534522176590841,-7265432098855454),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]⟩
def f12904 : AnnotatedLeaf := [⟨⟨2742625594594366,[9, 6, 2, 7, 1, 3, 4, 12, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨920705100101223,[9, 6, 2, 7, 10, 1, 4, 12, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨68394263343232345,[9, 6, 2, 7, 1, 8, 4, 12, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t12904 : CornerProof.Search := (.branch (2,0) .done (.branch (1,3) (.branch (0,3) .done (.branch (0,1) (.branch (1,0) .done .done) .done)) .done))
def cuts : List Cut := [c11659,c11813,c12247,c12498,c12603,c12604,c12755,c12904]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f11659,t11659,c11659.box),(f11813,t11813,c11813.box),(f12247,t12247,c12247.box),(f12498,t12498,c12498.box),(f12603,t12603,c12603.box),(f12604,t12604,c12604.box),(f12755,t12755,c12755.box),(f12904,t12904,c12904.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check11659 : FifthStrict.CornerKernel.rawCheck f11659 t11659 c11659.box = true := check_of_batch batchCheckOK 0 rfl
theorem area11659 : StrictCut c11659 := physical c11659 f11659 t11659 check11659
theorem check11813 : FifthStrict.CornerKernel.rawCheck f11813 t11813 c11813.box = true := check_of_batch batchCheckOK 1 rfl
theorem area11813 : StrictCut c11813 := physical c11813 f11813 t11813 check11813
theorem check12247 : FifthStrict.CornerKernel.rawCheck f12247 t12247 c12247.box = true := check_of_batch batchCheckOK 2 rfl
theorem area12247 : StrictCut c12247 := physical c12247 f12247 t12247 check12247
theorem check12498 : FifthStrict.CornerKernel.rawCheck f12498 t12498 c12498.box = true := check_of_batch batchCheckOK 3 rfl
theorem area12498 : StrictCut c12498 := physical c12498 f12498 t12498 check12498
theorem check12603 : FifthStrict.CornerKernel.rawCheck f12603 t12603 c12603.box = true := check_of_batch batchCheckOK 4 rfl
theorem area12603 : StrictCut c12603 := physical c12603 f12603 t12603 check12603
theorem check12604 : FifthStrict.CornerKernel.rawCheck f12604 t12604 c12604.box = true := check_of_batch batchCheckOK 5 rfl
theorem area12604 : StrictCut c12604 := physical c12604 f12604 t12604 check12604
theorem check12755 : FifthStrict.CornerKernel.rawCheck f12755 t12755 c12755.box = true := check_of_batch batchCheckOK 6 rfl
theorem area12755 : StrictCut c12755 := physical c12755 f12755 t12755 check12755
theorem check12904 : FifthStrict.CornerKernel.rawCheck f12904 t12904 c12904.box = true := check_of_batch batchCheckOK 7 rfl
theorem area12904 : StrictCut c12904 := physical c12904 f12904 t12904 check12904
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area11659
  · exact area11813
  · exact area12247
  · exact area12498
  · exact area12603
  · exact area12604
  · exact area12755
  · exact area12904
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0813
