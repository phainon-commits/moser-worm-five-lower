import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0034
def c2649 : Cut := ⟨2649,[(56593902016227524,58951981266903670),(311266461089251372,332489174345336692),(3537118876014220,7074237752028440),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,8159090380113834),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]⟩
def f2649 : AnnotatedLeaf := [⟨⟨21669748245513790,[0, 2, 10, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨32744157735581040,[0, 9, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17643688056833104,[0, 9, 2, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t2649 : CornerProof.Search := (.branch (0,3) .done .done)
def c2682 : Cut := ⟨2682,[(11790396253380733,14148475504056880),(311266461089251372,339563412097365133),(212227132560853208,226375608064910089),(-24477271140341506,-23117422743655867),(-3229080932824647,-2152720621883098),(-21757574346970227,-10878787173485114),(0,6749159973988000),(0,10878787173485113),(1765222263032855,8610882487532388)]⟩
def f2682 : AnnotatedLeaf := [⟨⟨23626914789356304,[5, 2, 3, 1, 8]⟩,.terminal⟩,⟨⟨30277532328560142,[4, 0, 2, 7, 1]⟩,.terminal⟩,⟨⟨18153146920011489,[5, 0, 2, 7, 1]⟩,.terminal⟩]
def t2682 : CornerProof.Search := (.branch (1,0) .done .done)
def c2920 : Cut := ⟨2920,[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(-11232766501316733,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(8159090380113834,9518938776799473),(-2152720621883098,-1076360310941549)]⟩
def f2920 : AnnotatedLeaf := [⟨⟨1277476226435543,[0, 2, 7, 10, 11, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨27868686087145773,[0, 2, 7, 10, 11, 5]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨42911431724346619,[0, 6, 2, 7, 10, 11, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t2920 : CornerProof.Search := (.branch (1,1) .done .done)
def c2938 : Cut := ⟨2938,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(-7534522176590841,-6996342021120067),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f2938 : AnnotatedLeaf := [⟨⟨4477582368351973,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨25564697912460210,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨42015313757115752,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t2938 : CornerProof.Search := (.branch (2,3) .done .done)
def c2943 : Cut := ⟨2943,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(-7534522176590841,-6996342021120067),(-13598483966856393,-10878787173485114),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f2943 : AnnotatedLeaf := [⟨⟨49748262948021467,[2, 7, 1, 8, 5, 4, 0, 6]⟩,(.rotate 6 .terminal)⟩,⟨⟨5358735198280261,[2, 7, 1, 8, 4, 0, 6]⟩,(.rotate 5 .terminal)⟩,⟨⟨16950595891626207,[4, 0, 6, 2, 7, 1, 3]⟩,(.rotate 1 .terminal)⟩]
def t2943 : CornerProof.Search := (.branch (1,0) .done .done)
def c3126 : Cut := ⟨3126,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(0,7074237752028440),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f3126 : AnnotatedLeaf := [⟨⟨25201341009340495,[0, 9, 6, 2, 7, 1, 11, 3, 8, 5, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨23641476980593023,[0, 6, 2, 7, 10, 11, 1, 3, 8, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨23214776047994417,[0, 9, 6, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩]
def t3126 : CornerProof.Search := (.branch (2,3) .done .done)
def c3464 : Cut := ⟨3464,[(66026219018932111,70742377520284405),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f3464 : AnnotatedLeaf := [⟨⟨19217476855340435,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨22072089820217499,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨30768027362370001,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t3464 : CornerProof.Search := (.branch (2,1) .done .done)
def c3605 : Cut := ⟨3605,[(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]⟩
def f3605 : AnnotatedLeaf := [⟨⟨15227727208871401,[0, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨7946354817293254,[0, 9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨48883512011763280,[0, 9, 6, 2, 7, 10, 1, 11, 3, 8, 5, 12]⟩,(.cut 4 10 true (.side 10 true) (.cut 0 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t3605 : CornerProof.Search := (.branch (1,1) .done .done)
def cuts : List Cut := [c2649,c2682,c2920,c2938,c2943,c3126,c3464,c3605]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f2649,t2649,c2649.box),(f2682,t2682,c2682.box),(f2920,t2920,c2920.box),(f2938,t2938,c2938.box),(f2943,t2943,c2943.box),(f3126,t3126,c3126.box),(f3464,t3464,c3464.box),(f3605,t3605,c3605.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check2649 : FifthStrict.CornerKernel.rawCheck f2649 t2649 c2649.box = true := check_of_batch batchCheckOK 0 rfl
theorem area2649 : StrictCut c2649 := physical c2649 f2649 t2649 check2649
theorem check2682 : FifthStrict.CornerKernel.rawCheck f2682 t2682 c2682.box = true := check_of_batch batchCheckOK 1 rfl
theorem area2682 : StrictCut c2682 := physical c2682 f2682 t2682 check2682
theorem check2920 : FifthStrict.CornerKernel.rawCheck f2920 t2920 c2920.box = true := check_of_batch batchCheckOK 2 rfl
theorem area2920 : StrictCut c2920 := physical c2920 f2920 t2920 check2920
theorem check2938 : FifthStrict.CornerKernel.rawCheck f2938 t2938 c2938.box = true := check_of_batch batchCheckOK 3 rfl
theorem area2938 : StrictCut c2938 := physical c2938 f2938 t2938 check2938
theorem check2943 : FifthStrict.CornerKernel.rawCheck f2943 t2943 c2943.box = true := check_of_batch batchCheckOK 4 rfl
theorem area2943 : StrictCut c2943 := physical c2943 f2943 t2943 check2943
theorem check3126 : FifthStrict.CornerKernel.rawCheck f3126 t3126 c3126.box = true := check_of_batch batchCheckOK 5 rfl
theorem area3126 : StrictCut c3126 := physical c3126 f3126 t3126 check3126
theorem check3464 : FifthStrict.CornerKernel.rawCheck f3464 t3464 c3464.box = true := check_of_batch batchCheckOK 6 rfl
theorem area3464 : StrictCut c3464 := physical c3464 f3464 t3464 check3464
theorem check3605 : FifthStrict.CornerKernel.rawCheck f3605 t3605 c3605.box = true := check_of_batch batchCheckOK 7 rfl
theorem area3605 : StrictCut c3605 := physical c3605 f3605 t3605 check3605
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area2649
  · exact area2682
  · exact area2920
  · exact area2938
  · exact area2943
  · exact area3126
  · exact area3464
  · exact area3605
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0034
