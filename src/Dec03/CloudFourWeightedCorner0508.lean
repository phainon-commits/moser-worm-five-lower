import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0508
def c33754 : Cut := ⟨33754,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,7074237752028440),(1359848396685639,2719696793371278),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]⟩
def f33754 : AnnotatedLeaf := [⟨⟨19286536421120821,[0, 6, 2, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨25762821636361779,[0, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨27008235980445334,[0, 9, 6, 2, 10, 1, 8, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩]
def t33754 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (1,0) .done .done)) .done)
def c33820 : Cut := ⟨33820,[(67205258644270184,68384298269608258),(339563412097365133,340447691816368688),(3537118876014220,10611356628042660),(1359848396685639,2039772595028458),(-7112664595175493,-6458161865649292),(-3399620991714099,-2719696793371279),(-8072702332061615,-7534522176590841),(0,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
def f33820 : AnnotatedLeaf := [⟨⟨12477336703163469,[0, 9, 6, 2, 1, 11, 5]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨22359367040874644,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨37220890293889821,[0, 9, 6, 2, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩]
def t33820 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (2,0) .done .done) .done))
def c33977 : Cut := ⟨33977,[(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(-12371226767376108,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(-4843621399236970,-4305441243766195)]⟩
def f33977 : AnnotatedLeaf := [⟨⟨22883113749669878,[0, 9, 2, 7, 10, 11, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 11 true) .terminal .terminal))⟩,⟨⟨29713171487447567,[0, 6, 2, 7, 10, 11, 1, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨19461308800810489,[0, 6, 2, 7, 10, 11, 1, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t33977 : CornerProof.Search := (.branch (1,1) .done (.branch (0,3) .done (.branch (0,1) .done .done)))
def c34046 : Cut := ⟨34046,[(4716158501352293,9432317002704587),(367860363105478894,382008838609535774),(0,7074237752028440),(16318180760227669,19037877553598947),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(0,2152720621883097)]⟩
def f34046 : AnnotatedLeaf := [⟨⟨28607310365161327,[0, 2, 10, 1, 11, 8, 5]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨27103416640237251,[0, 6, 10, 1, 11, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨16346867032529357,[0, 6, 10, 1, 11, 4, 5]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t34046 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done (.branch (1,3) .done .done)) .done)
def c34072 : Cut := ⟨34072,[(56593902016227524,61310060517579817),(99039328528398163,113187804032455044),(0,14148475504056880),(-19037877553598949,-16318180760227671),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]⟩
def f34072 : AnnotatedLeaf := [⟨⟨3800190327906842,[4, 8, 2, 5, 1, 11]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨34847423789524027,[4, 0, 8, 2, 1, 11, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨33409979920497066,[4, 8, 2, 5, 10, 1, 3]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩]
def t34072 : CornerProof.Search := (.branch (1,0) .done (.branch (2,0) (.branch (1,3) .done .done) .done))
def c34135 : Cut := ⟨34135,[(66026219018932111,70742377520284405),(339563412097365133,341331971535372243),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f34135 : AnnotatedLeaf := [⟨⟨9049384364364180,[4, 11, 6, 2, 7, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨20028520816803957,[4, 6, 2, 7, 12, 1, 3, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨42979688856759798,[4, 11, 6, 2, 7, 12, 1, 8, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t34135 : CornerProof.Search := (.branch (2,1) .done (.branch (1,1) (.branch (2,3) .done .done) .done))
def c34326 : Cut := ⟨34326,[(0,2358079250676146),(116724922908469264,120262041784483484),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(6458161865649291,8610882487532388),(5439393586742556,6799241983428195),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]⟩
def f34326 : AnnotatedLeaf := [⟨⟨21452114207450511,[0, 9, 2, 5, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩,⟨⟨8056172319989313,[0, 9, 8, 5, 10, 1, 6, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨42549307510488110,[0, 9, 2, 5, 10, 1, 6, 4, 7]⟩,(.rotate 6 .terminal)⟩]
def t34326 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) (.branch (0,1) .done .done) .done))
def c34342 : Cut := ⟨34342,[(0,4716158501352293),(125567720098504814,127336279536511924),(0,3537118876014220),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(-1359848396685640,0),(8072702332061613,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f34342 : AnnotatedLeaf := [⟨⟨10256163588252419,[0, 8, 10, 1, 4, 7, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨15705307215986654,[0, 8, 5, 10, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨46096123233688862,[0, 2, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t34342 : CornerProof.Search := (.branch (2,3) .done (.branch (0,3) (.branch (0,1) .done .done) .done))
def cuts : List Cut := [c33754,c33820,c33977,c34046,c34072,c34135,c34326,c34342]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f33754,t33754,c33754.box),(f33820,t33820,c33820.box),(f33977,t33977,c33977.box),(f34046,t34046,c34046.box),(f34072,t34072,c34072.box),(f34135,t34135,c34135.box),(f34326,t34326,c34326.box),(f34342,t34342,c34342.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check33754 : FifthStrict.CornerKernel.rawCheck f33754 t33754 c33754.box = true := check_of_batch batchCheckOK 0 rfl
theorem area33754 : StrictCut c33754 := physical c33754 f33754 t33754 check33754
theorem check33820 : FifthStrict.CornerKernel.rawCheck f33820 t33820 c33820.box = true := check_of_batch batchCheckOK 1 rfl
theorem area33820 : StrictCut c33820 := physical c33820 f33820 t33820 check33820
theorem check33977 : FifthStrict.CornerKernel.rawCheck f33977 t33977 c33977.box = true := check_of_batch batchCheckOK 2 rfl
theorem area33977 : StrictCut c33977 := physical c33977 f33977 t33977 check33977
theorem check34046 : FifthStrict.CornerKernel.rawCheck f34046 t34046 c34046.box = true := check_of_batch batchCheckOK 3 rfl
theorem area34046 : StrictCut c34046 := physical c34046 f34046 t34046 check34046
theorem check34072 : FifthStrict.CornerKernel.rawCheck f34072 t34072 c34072.box = true := check_of_batch batchCheckOK 4 rfl
theorem area34072 : StrictCut c34072 := physical c34072 f34072 t34072 check34072
theorem check34135 : FifthStrict.CornerKernel.rawCheck f34135 t34135 c34135.box = true := check_of_batch batchCheckOK 5 rfl
theorem area34135 : StrictCut c34135 := physical c34135 f34135 t34135 check34135
theorem check34326 : FifthStrict.CornerKernel.rawCheck f34326 t34326 c34326.box = true := check_of_batch batchCheckOK 6 rfl
theorem area34326 : StrictCut c34326 := physical c34326 f34326 t34326 check34326
theorem check34342 : FifthStrict.CornerKernel.rawCheck f34342 t34342 c34342.box = true := check_of_batch batchCheckOK 7 rfl
theorem area34342 : StrictCut c34342 := physical c34342 f34342 t34342 check34342
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area33754
  · exact area33820
  · exact area33977
  · exact area34046
  · exact area34072
  · exact area34135
  · exact area34326
  · exact area34342
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0508
