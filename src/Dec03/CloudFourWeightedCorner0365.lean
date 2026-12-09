import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0365
def c34257 : Cut := ⟨34257,[(56593902016227524,58951981266903670),(24759832132099540,28296951008113761),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-6458161865649292,-4305441243766195),(-21757574346970227,-19037877553598949),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f34257 : AnnotatedLeaf := [⟨⟨12072502583819560,[4, 11, 2, 1, 9, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨29345601117919679,[4, 0, 2, 12, 1, 7, 10]⟩,(.rotate 1 .terminal)⟩,⟨⟨17416482193624685,[5, 6, 1, 4, 11]⟩,.terminal⟩,⟨⟨13223008142564009,[4, 0, 5, 6, 1, 9]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t34257 : CornerProof.Search := (.branch (1,0) (.branch (0,3) .done .done) .done)
def c34512 : Cut := ⟨34512,[(9432317002704587,14148475504056880),(261746796825052290,268821034577080730),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]⟩
def f34512 : AnnotatedLeaf := [⟨⟨545100134456612,[0, 7, 10, 1, 4, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨29270282095772400,[0, 2, 3, 1, 5, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨42004655790439196,[0, 7, 3, 1, 4]⟩,.terminal⟩,⟨⟨237556017259726,[9, 7, 10, 1, 5, 6]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t34512 : CornerProof.Search := (.branch (0,1) .done (.branch (1,0) .done .done))
def c34587 : Cut := ⟨34587,[(61310060517579817,62489100142917890),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(679924198342819,1019886297514229),(-3229080932824647,-2959990855089260),(-2719696793371279,-2379734694199870),(-4305441243766195,-2854184006019756),(-1359848396685640,0),(-1076360310941549,0)]⟩
def f34587 : AnnotatedLeaf := [⟨⟨16364364977898004,[0, 2, 7, 10, 1, 3, 8, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨14424941753835624,[2, 7, 1, 11, 8, 5, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨17922976932332860,[0, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨23345310373861446,[0, 9, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t34587 : CornerProof.Search := (.branch (1,0) (.branch (1,3) .done .done) .done)
def c34815 : Cut := ⟨34815,[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-24477271140341506,-21757574346970227),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291)]⟩
def f34815 : AnnotatedLeaf := [⟨⟨7882444343067630,[4, 0, 6, 2, 7, 1, 9, 10]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨32986084406207138,[4, 11, 6, 2, 1, 9, 8]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨23219799326989989,[4, 0, 6, 2, 7, 1, 10]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7969265961663177,[2, 7, 1, 8, 4, 11, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩]
def t34815 : CornerProof.Search := (.branch (2,1) (.branch (1,1) .done .done) .done)
def c34840 : Cut := ⟨34840,[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-10225422953944712,-9687242798473938),(-10878787173485114,-8159090380113836),(-8610882487532389,-6259533666531862),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f34840 : AnnotatedLeaf := [⟨⟨20763897531113814,[2, 7, 1, 8, 5, 12, 9]⟩,(.rotate 6 .terminal)⟩,⟨⟨20091824349914999,[0, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17076073671234529,[0, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨14125798485664592,[0, 6, 2, 7, 1, 11, 5, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t34840 : CornerProof.Search := (.branch (1,0) (.branch (2,0) .done .done) .done)
def c35125 : Cut := ⟨35125,[(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(0,3537118876014220),(16318180760227669,21757574346970226),(-14609350770288898,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-7534522176590841,-6458161865649292)]⟩
def f35125 : AnnotatedLeaf := [⟨⟨30133380102880950,[0, 9, 6, 2, 7, 11, 1, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3776044116375108,[0, 9, 6, 2, 7, 3, 8, 4]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1724020811625878,[0, 9, 6, 2, 3, 1, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨36424149007045997,[0, 9, 2, 7, 11, 1, 5]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t35125 : CornerProof.Search := (.branch (1,0) (.branch (1,3) .done .done) .done)
def c2582 : Cut := ⟨2582,[(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-8159090380113836,-6799241983428197),(-2152720621883098,-1076360310941549),(-10878787173485114,-6799241983428197),(-3229080932824647,-1076360310941549),(-2719696793371279,-2039772595028460),(-538180155470775,0)]⟩
def f2582 : AnnotatedLeaf := [⟨⟨8120563914649764,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6864545432168418,[0, 6, 2, 7, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨19482710247045014,[2, 10, 1, 5, 12, 0, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨4895746921119536,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨32694027522945203,[0, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t2582 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) .done .done))
def c2597 : Cut := ⟨2597,[(66026219018932111,68384298269608258),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-5439393586742557),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-2152720621883098,-1076360310941549)]⟩
def f2597 : AnnotatedLeaf := [⟨⟨1213224918576895,[0, 9, 6, 2, 10, 1, 8, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨13608150263315647,[0, 9, 6, 2, 7, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨11604519327516445,[0, 9, 6, 2, 7, 1, 11, 5, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨29165318363445417,[0, 6, 2, 7, 10, 1, 11, 3, 8, 5, 4, 12]⟩,(.cut 2 8 true (.side 7 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨16466381165073530,[0, 9, 6, 2, 10, 1, 11, 3, 5, 4, 12]⟩,(.cut 1 7 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t2597 : CornerProof.Search := (.branch (0,3) (.branch (2,3) .done .done) .done)
def cuts : List Cut := [c34257,c34512,c34587,c34815,c34840,c35125,c2582,c2597]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f34257,t34257,c34257.box),(f34512,t34512,c34512.box),(f34587,t34587,c34587.box),(f34815,t34815,c34815.box),(f34840,t34840,c34840.box),(f35125,t35125,c35125.box),(f2582,t2582,c2582.box),(f2597,t2597,c2597.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check34257 : FifthStrict.CornerKernel.rawCheck f34257 t34257 c34257.box = true := check_of_batch batchCheckOK 0 rfl
theorem area34257 : StrictCut c34257 := physical c34257 f34257 t34257 check34257
theorem check34512 : FifthStrict.CornerKernel.rawCheck f34512 t34512 c34512.box = true := check_of_batch batchCheckOK 1 rfl
theorem area34512 : StrictCut c34512 := physical c34512 f34512 t34512 check34512
theorem check34587 : FifthStrict.CornerKernel.rawCheck f34587 t34587 c34587.box = true := check_of_batch batchCheckOK 2 rfl
theorem area34587 : StrictCut c34587 := physical c34587 f34587 t34587 check34587
theorem check34815 : FifthStrict.CornerKernel.rawCheck f34815 t34815 c34815.box = true := check_of_batch batchCheckOK 3 rfl
theorem area34815 : StrictCut c34815 := physical c34815 f34815 t34815 check34815
theorem check34840 : FifthStrict.CornerKernel.rawCheck f34840 t34840 c34840.box = true := check_of_batch batchCheckOK 4 rfl
theorem area34840 : StrictCut c34840 := physical c34840 f34840 t34840 check34840
theorem check35125 : FifthStrict.CornerKernel.rawCheck f35125 t35125 c35125.box = true := check_of_batch batchCheckOK 5 rfl
theorem area35125 : StrictCut c35125 := physical c35125 f35125 t35125 check35125
theorem check2582 : FifthStrict.CornerKernel.rawCheck f2582 t2582 c2582.box = true := check_of_batch batchCheckOK 6 rfl
theorem area2582 : StrictCut c2582 := physical c2582 f2582 t2582 check2582
theorem check2597 : FifthStrict.CornerKernel.rawCheck f2597 t2597 c2597.box = true := check_of_batch batchCheckOK 7 rfl
theorem area2597 : StrictCut c2597 := physical c2597 f2597 t2597 check2597
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area34257
  · exact area34512
  · exact area34587
  · exact area34815
  · exact area34840
  · exact area35125
  · exact area2582
  · exact area2597
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0365
