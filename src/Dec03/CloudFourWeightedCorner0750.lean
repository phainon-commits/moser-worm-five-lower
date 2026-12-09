import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0750
def c26548 : Cut := ⟨26548,[(56593902016227524,58951981266903670),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-11843799766663614,-8610882487532389),(-8159090380113836,-5439393586742557),(0,2152720621883097)]⟩
def f26548 : AnnotatedLeaf := [⟨⟨22390891999734088,[8, 5, 1, 4, 11]⟩,.terminal⟩,⟨⟨4454744218324810,[8, 5, 1, 6, 4, 11]⟩,(.rotate 5 .terminal)⟩,⟨⟨7184022221744936,[11, 8, 1, 6, 10]⟩,.terminal⟩,⟨⟨16520928996399405,[2, 1, 6, 4, 11, 7]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨21507006601724694,[11, 2, 1, 6, 4]⟩,.terminal⟩]
def t26548 : CornerProof.Search := (.branch (2,0) .done (.branch (1,0) (.branch (0,0) .done .done) (.branch (1,3) .done .done)))
def c26589 : Cut := ⟨26589,[(58951981266903670,60131020892241743),(332489174345336692,339563412097365133),(1768559438007110,3537118876014220),(-6799241983428197,-6119317785085377),(-2690900777353873,-2152720621883098),(-10878787173485114,-6799241983428197),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-538180155470775,0)]⟩
def f26589 : AnnotatedLeaf := [⟨⟨25050065458145090,[0, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨12209179254390378,[2, 7, 10, 1, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨2706970269342675,[0, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨24266493958811687,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7824885097238104,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t26589 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) (.branch (0,3) .done (.branch (2,1) .done .done)) .done))
def c26590 : Cut := ⟨26590,[(58951981266903670,60131020892241743),(330720614907329582,339563412097365133),(1768559438007110,3537118876014220),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-9518938776799475,-5439393586742557),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-538180155470775,0)]⟩
def f26590 : AnnotatedLeaf := [⟨⟨15130236902148023,[2, 10, 1, 5, 12, 0, 6]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7209221346049973,[2, 1, 11, 4, 12, 0, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3100372598203193,[0, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15542666684544660,[0, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨31075096506982085,[0, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t26590 : CornerProof.Search := (.branch (0,1) .done (.branch (2,3) .done (.branch (2,1) (.branch (1,3) .done .done) .done)))
def c26592 : Cut := ⟨26592,[(58951981266903670,61310060517579817),(325414936593308252,339563412097365133),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f26592 : AnnotatedLeaf := [⟨⟨9386199573295965,[0, 6, 2, 10, 1, 3, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5345041301051699,[0, 6, 2, 7, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨29140248114493060,[0, 6, 2, 10, 1, 11, 3, 8, 4]⟩,(.cut 2 8 true (.side 10 true) (.cut 1 3 true (.side 1 true) .terminal (.cut 0 4 true (.side 3 true) .terminal .terminal)) .terminal)⟩,⟨⟨26181642206361210,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨2004462842726000,[0, 6, 2, 7, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩]
def t26592 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done (.branch (2,1) .done (.branch (1,3) .done .done))) .done)
def c26594 : Cut := ⟨26594,[(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-9518938776799475,-8159090380113836),(-4305441243766195,-3229080932824647),(-10878787173485114,-6799241983428197),(-6373228300132726,-2152720621883098),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]⟩
def f26594 : AnnotatedLeaf := [⟨⟨30361401777889357,[0, 6, 2, 7, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨17366275488467800,[0, 6, 2, 1, 11, 8, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9123359348045222,[2, 7, 10, 1, 11, 8, 4, 0]⟩,(.rotate 7 .terminal)⟩,⟨⟨1916144445703242,[0, 6, 2, 10, 1, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨13290412977822313,[2, 7, 10, 1, 11, 5, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t26594 : CornerProof.Search := (.branch (0,3) .done (.branch (2,0) (.branch (1,1) .done (.branch (0,0) .done .done)) .done))
def c26603 : Cut := ⟨26603,[(60131020892241743,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2690900777353873,-2152720621883098),(-9518938776799475,-6799241983428197),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,-538180155470775)]⟩
def f26603 : AnnotatedLeaf := [⟨⟨2969935670727556,[4, 0, 9, 2, 1, 8]⟩,(.rotate 1 .terminal)⟩,⟨⟨22048317321416764,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18073460966854196,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3291078425334828,[9, 2, 7, 1, 5, 12, 0]⟩,.terminal⟩,⟨⟨25674801653594589,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t26603 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) .done (.branch (2,0) .done (.branch (1,0) .done .done))))
def c26608 : Cut := ⟨26608,[(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(-8610882487532389,-251196375695918),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f26608 : AnnotatedLeaf := [⟨⟨28926023121203715,[2, 1, 11, 4, 0, 9, 6]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨14477796085544980,[2, 7, 1, 11, 8, 4, 0, 9]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨16595315347761451,[2, 7, 10, 1, 5, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨9903859311251806,[2, 10, 1, 3, 4, 0, 9, 6]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2154600172165982,[4, 0, 6, 2, 10, 1, 11, 8]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩]
def t26608 : CornerProof.Search := (.branch (2,3) (.branch (0,3) .done (.branch (2,0) .done (.branch (2,1) .done .done))) .done)
def c26661 : Cut := ⟨26661,[(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098),(-8159090380113836,-2719696793371279),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(0,1076360310941548)]⟩
def f26661 : AnnotatedLeaf := [⟨⟨11438020672998304,[0, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12322976125394206,[0, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3192141396682494,[0, 6, 2, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨24830253382414167,[2, 1, 11, 4, 12, 0, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨20274202460438762,[0, 2, 1, 11, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t26661 : CornerProof.Search := (.branch (2,1) (.branch (2,3) (.branch (2,0) (.branch (0,3) .done .done) .done) .done) .done)
def cuts : List Cut := [c26548,c26589,c26590,c26592,c26594,c26603,c26608,c26661]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f26548,t26548,c26548.box),(f26589,t26589,c26589.box),(f26590,t26590,c26590.box),(f26592,t26592,c26592.box),(f26594,t26594,c26594.box),(f26603,t26603,c26603.box),(f26608,t26608,c26608.box),(f26661,t26661,c26661.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check26548 : FifthStrict.CornerKernel.rawCheck f26548 t26548 c26548.box = true := check_of_batch batchCheckOK 0 rfl
theorem area26548 : StrictCut c26548 := physical c26548 f26548 t26548 check26548
theorem check26589 : FifthStrict.CornerKernel.rawCheck f26589 t26589 c26589.box = true := check_of_batch batchCheckOK 1 rfl
theorem area26589 : StrictCut c26589 := physical c26589 f26589 t26589 check26589
theorem check26590 : FifthStrict.CornerKernel.rawCheck f26590 t26590 c26590.box = true := check_of_batch batchCheckOK 2 rfl
theorem area26590 : StrictCut c26590 := physical c26590 f26590 t26590 check26590
theorem check26592 : FifthStrict.CornerKernel.rawCheck f26592 t26592 c26592.box = true := check_of_batch batchCheckOK 3 rfl
theorem area26592 : StrictCut c26592 := physical c26592 f26592 t26592 check26592
theorem check26594 : FifthStrict.CornerKernel.rawCheck f26594 t26594 c26594.box = true := check_of_batch batchCheckOK 4 rfl
theorem area26594 : StrictCut c26594 := physical c26594 f26594 t26594 check26594
theorem check26603 : FifthStrict.CornerKernel.rawCheck f26603 t26603 c26603.box = true := check_of_batch batchCheckOK 5 rfl
theorem area26603 : StrictCut c26603 := physical c26603 f26603 t26603 check26603
theorem check26608 : FifthStrict.CornerKernel.rawCheck f26608 t26608 c26608.box = true := check_of_batch batchCheckOK 6 rfl
theorem area26608 : StrictCut c26608 := physical c26608 f26608 t26608 check26608
theorem check26661 : FifthStrict.CornerKernel.rawCheck f26661 t26661 c26661.box = true := check_of_batch batchCheckOK 7 rfl
theorem area26661 : StrictCut c26661 := physical c26661 f26661 t26661 check26661
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area26548
  · exact area26589
  · exact area26590
  · exact area26592
  · exact area26594
  · exact area26603
  · exact area26608
  · exact area26661
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0750
