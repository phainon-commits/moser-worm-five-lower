import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0960
def c33606 : Cut := ⟨33606,[(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-2039772595028460,-1359848396685640),(-7534522176590841,-6996342021120067),(-5439393586742557,-4079545190056918),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-3229080932824647,0)]⟩
def f33606 : AnnotatedLeaf := [⟨⟨6161644722068029,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨13312196407555130,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨5476561686380854,[0, 6, 2, 10, 1, 11, 8, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨30914641219576716,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨16192550002347205,[6, 2, 7, 10, 1, 11, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t33606 : CornerProof.Search := (.branch (2,1) (.branch (1,0) .done (.branch (0,3) .done (.branch (1,1) .done (.branch (2,3) .done (.branch (2,0) .done .done))))) .done)
theorem check33606 : FifthStrict.CornerKernel.rawCheck f33606 t33606 c33606.box = true := by decide +kernel
theorem area33606 : StrictCut c33606 := physical c33606 f33606 t33606 check33606
def c34069 : Cut := ⟨34069,[(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-13598483966856393),(-12776605497610922,-8610882487532389),(-8159090380113836,-5439393586742557),(0,2152720621883097)]⟩
def f34069 : AnnotatedLeaf := [⟨⟨35757175702065216,[6, 7, 1, 4, 11]⟩,.terminal⟩,⟨⟨183186040542319,[4, 5, 6, 7, 1, 9, 8]⟩,(.rotate 3 .terminal)⟩,⟨⟨6509772468860610,[6, 7, 12, 1, 8, 4, 11]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨19712542862628090,[11, 0, 2, 1, 8, 10]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9894916963831699,[10, 5, 2, 1, 8]⟩,.terminal⟩]
def t34069 : CornerProof.Search := (.branch (1,1) .done (.branch (2,0) .done (.branch (0,1) (.branch (2,3) .done (.branch (2,1) (.branch (1,0) .done .done) .done)) .done)))
theorem check34069 : FifthStrict.CornerKernel.rawCheck f34069 t34069 c34069.box = true := by decide +kernel
theorem area34069 : StrictCut c34069 := physical c34069 f34069 t34069 check34069
def c34643 : Cut := ⟨34643,[(56593902016227524,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]⟩
def f34643 : AnnotatedLeaf := [⟨⟨7380554113956059,[0, 9, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨22800935787863576,[0, 9, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15682513149524529,[0, 9, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨23610097099758507,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨2583493886825263,[0, 9, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t34643 : CornerProof.Search := (.branch (0,3) .done (.branch (1,3) (.branch (2,0) (.branch (0,0) .done (.branch (0,1) .done (.branch (1,0) .done .done))) .done) .done))
theorem check34643 : FifthStrict.CornerKernel.rawCheck f34643 t34643 c34643.box = true := by decide +kernel
theorem area34643 : StrictCut c34643 := physical c34643 f34643 t34643 check34643
def c2700 : Cut := ⟨2700,[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,14148475504056880),(-19717801751941769,-19037877553598949),(-8610882487532389,-7534522176590841),(-17678029156913310,-16318180760227671),(-9149062643003164,-8610882487532389),(-5439393586742557,0),(-6458161865649292,0)]⟩
def f2700 : AnnotatedLeaf := [⟨⟨4271517469513377,[4, 0, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5809353925646855,[4, 9, 6, 2, 7, 1, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨19443413893235336,[4, 0, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨9956297361771760,[4, 9, 6, 2, 7, 10, 1, 11, 8]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨18775559251154022,[4, 9, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨13801452136606583,[4, 9, 6, 2, 7, 1, 11, 3, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t2700 : CornerProof.Search := (.branch (2,3) (.branch (1,3) .done (.branch (0,3) .done .done)) (.branch (0,3) (.branch (1,0) .done .done) (.branch (1,3) .done .done)))
theorem check2700 : FifthStrict.CornerKernel.rawCheck f2700 t2700 c2700.box = true := by decide +kernel
theorem area2700 : StrictCut c2700 := physical c2700 f2700 t2700 check2700
def c2827 : Cut := ⟨2827,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-8610882487532389,-7534522176590841),(-8159090380113836,-6799241983428197),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-3229080932824647,0)]⟩
def f2827 : AnnotatedLeaf := [⟨⟨19164348378075055,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨5824672433405914,[0, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨14032963746937138,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨2078680149051113,[0, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨6242985141900878,[0, 9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨24713944188557835,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t2827 : CornerProof.Search := (.branch (2,1) (.branch (2,3) .done (.branch (1,3) (.branch (1,0) .done .done) (.branch (1,0) .done .done))) (.branch (0,0) .done .done))
theorem check2827 : FifthStrict.CornerKernel.rawCheck f2827 t2827 c2827.box = true := by decide +kernel
theorem area2827 : StrictCut c2827 := physical c2827 f2827 t2827 check2827
def c2846 : Cut := ⟨2846,[(0,9432317002704587),(435065621749749076,438602740625763297),(0,14148475504056880),(-16318180760227671,-10878787173485114),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,6458161865649291)]⟩
def f2846 : AnnotatedLeaf := [⟨⟨9256909289187781,[0, 6, 10, 1, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7015639974536505,[4, 0, 6, 10, 1]⟩,.terminal⟩,⟨⟨28315864678790184,[8, 0, 6, 10, 1, 11, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7757350694735774,[0, 2, 6, 1, 11, 7, 8, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨18788295537451559,[8, 9, 6, 1, 11, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨923533863226131,[9, 6, 10, 1, 7, 8]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t2846 : CornerProof.Search := (.branch (2,3) (.branch (0,0) .done .done) (.branch (1,3) (.branch (0,1) (.branch (2,2) (.branch (0,3) .done .done) .done) .done) .done))
theorem check2846 : FifthStrict.CornerKernel.rawCheck f2846 t2846 c2846.box = true := by decide +kernel
theorem area2846 : StrictCut c2846 := physical c2846 f2846 t2846 check2846
def c2869 : Cut := ⟨2869,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,10611356628042660),(-1359848396685640,0),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]⟩
def f2869 : AnnotatedLeaf := [⟨⟨956366979887008,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨745134394151638,[0, 9, 2, 7, 1, 11, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨905382989462458,[0, 6, 2, 7, 1, 11, 8, 5, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨20917218674205987,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 6 true (.side 12 true) .terminal .terminal))⟩,⟨⟨21709110016196495,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 6 true (.side 12 true) .terminal .terminal))⟩,⟨⟨26824380984024348,[0, 6, 2, 7, 10, 1, 11, 3, 5, 4, 12]⟩,(.cut 1 7 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t2869 : CornerProof.Search := (.branch (2,3) (.branch (0,1) (.branch (1,3) .done (.branch (0,0) (.branch (2,1) .done .done) .done)) .done) (.branch (0,1) .done .done))
theorem check2869 : FifthStrict.CornerKernel.rawCheck f2869 t2869 c2869.box = true := by decide +kernel
theorem area2869 : StrictCut c2869 := physical c2869 f2869 t2869 check2869
def c3515 : Cut := ⟨3515,[(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-6458161865649292,-4305441243766195),(-11558711371827934,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f3515 : AnnotatedLeaf := [⟨⟨239162397203614,[0, 6, 2, 7, 1, 11, 3, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨20206066549172957,[0, 6, 2, 7, 1, 11, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨14981080117317473,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨8558959730823696,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨8079940085037159,[0, 9, 6, 2, 10, 1, 8, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨19992385158373034,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t3515 : CornerProof.Search := (.branch (1,3) (.branch (0,0) .done .done) (.branch (0,0) (.branch (2,0) (.branch (2,3) .done .done) .done) (.branch (2,0) .done .done)))
theorem check3515 : FifthStrict.CornerKernel.rawCheck f3515 t3515 c3515.box = true := by decide +kernel
theorem area3515 : StrictCut c3515 := physical c3515 f3515 t3515 check3515
def cuts : List Cut := [c33606,c34069,c34643,c2700,c2827,c2846,c2869,c3515]
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area33606
  · exact area34069
  · exact area34643
  · exact area2700
  · exact area2827
  · exact area2846
  · exact area2869
  · exact area3515
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0960
