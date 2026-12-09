import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0693
def c34447 : Cut := ⟨34447,[(61310060517579817,63668139768255964),(198078657056796327,212227132560853208),(0,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(-10447822953335253,0),(-8610882487532389,-3662508081538722),(-10651980852219153,0),(-7143638551972696,0)]⟩
def f34447 : AnnotatedLeaf := [⟨⟨42451226604593761,[0, 2, 1, 3, 6]⟩,.terminal⟩,⟨⟨692325544463927,[0, 8, 1, 3, 6]⟩,.terminal⟩,⟨⟨28914041888870247,[0, 7, 8, 1, 3, 4]⟩,(.rotate 3 .terminal)⟩]
def t34447 : CornerProof.Search := (.branch (1,0) .done (.branch (0,1) (.branch (0,3) (.branch (0,0) .done .done) .done) .done))
def c34575 : Cut := ⟨34575,[(60720540704910780,61310060517579817),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-2719696793371279,-2039772595028460),(-3498171010560034,-3229080932824647),(-5779355685913967,-5439393586742557),(-4305441243766195,-3767261088295421),(-1359848396685640,-1189867347099935),(-1076360310941549,-538180155470775)]⟩
def f34575 : AnnotatedLeaf := [⟨⟨1607211273957154,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨53589220201574863,[0, 9, 6, 2, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨16861162562395918,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t34575 : CornerProof.Search := (.branch (1,3) (.branch (2,3) (.branch (0,3) .done (.branch (0,0) .done .done)) .done) .done)
def c34634 : Cut := ⟨34634,[(66026219018932111,70742377520284405),(339121272237863355,339563412097365133),(1768559438007110,3537118876014220),(-13598483966856393,-12238635570170754),(-4574531321501583,-4305441243766195),(-13598483966856393,-12238635570170754),(-5381801554707744,-4305441243766195),(-4079545190056918,-2719696793371279),(0,1076360310941548)]⟩
def f34634 : AnnotatedLeaf := [⟨⟨5428314515486443,[2, 1, 5, 4, 12, 0, 6]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨25900323666687210,[0, 6, 2, 10, 1, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨40728955855754282,[0, 6, 2, 7, 1, 11, 5, 4]⟩,(.rotate 1 .terminal)⟩]
def t34634 : CornerProof.Search := (.branch (2,1) (.branch (2,0) (.branch (2,3) (.branch (1,1) .done .done) .done) .done) .done)
def c34919 : Cut := ⟨34919,[(69563337894946331,70742377520284405),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-11983724805646164,-10763603109415486),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-6119317785085377,-5439393586742557),(-4574531321501583,-4305441243766195)]⟩
def f34919 : AnnotatedLeaf := [⟨⟨20430487908191450,[9, 6, 2, 10, 1, 8, 5, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7340225863854188,[0, 9, 6, 2, 1, 8, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨44286880265882296,[0, 9, 6, 2, 7, 10, 1, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t34919 : CornerProof.Search := (.branch (2,3) .done (.branch (0,1) .done (.branch (1,0) .done (.branch (1,1) .done .done))))
def c35007 : Cut := ⟨35007,[(64847179393594037,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-3059658892542689,-2719696793371279),(-1076360310941549,0)]⟩
def f35007 : AnnotatedLeaf := [⟨⟨25144197824058943,[12, 0, 9, 2, 1, 11, 8, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨17502157214367418,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨29411238999501573,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t35007 : CornerProof.Search := (.branch (2,3) (.branch (1,1) .done (.branch (0,1) .done (.branch (1,0) .done .done))) .done)
def c2434 : Cut := ⟨2434,[(56593902016227524,75458536021636699),(83122293586334172,84890853024341283),(0,14148475504056880),(10878787173485113,19037877553598947),(-12916323731298583,-8610882487532389),(5439393586742556,8159090380113834),(-15069044353181680,-12916323731298583),(0,10878787173485113),(-8610882487532389,0)]⟩
def f2434 : AnnotatedLeaf := [⟨⟨18003863905406421,[5, 10, 1, 7, 0, 8]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13519059492634402,[0, 8, 5, 1, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨25814114897928956,[0, 9, 5, 11, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨14720555741958156,[0, 9, 5, 1, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩]
def t2434 : CornerProof.Search := (.branch (1,1) .done (.branch (1,0) .done (.branch (2,2) (.branch (1,3) .done .done) .done)))
def c2616 : Cut := ⟨2616,[(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-679924198342820,0),(-5381801554707744,-4305441243766195),(-4079545190056918,-1359848396685640),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
def f2616 : AnnotatedLeaf := [⟨⟨2628912727679585,[0, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨35026574676857816,[0, 6, 2, 7, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨33805929626321640,[0, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨596177007068893,[0, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t2616 : CornerProof.Search := (.branch (2,0) (.branch (0,1) .done (.branch (1,3) .done (.branch (1,0) .done .done))) .done)
def c2644 : Cut := ⟨2644,[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f2644 : AnnotatedLeaf := [⟨⟨9242027234306009,[0, 9, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨32316874401190545,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨11415702922937601,[0, 9, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨19082989479493779,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t2644 : CornerProof.Search := (.branch (1,1) .done (.branch (1,3) .done (.branch (0,3) .done (.branch (1,0) .done .done))))
def cuts : List Cut := [c34447,c34575,c34634,c34919,c35007,c2434,c2616,c2644]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f34447,t34447,c34447.box),(f34575,t34575,c34575.box),(f34634,t34634,c34634.box),(f34919,t34919,c34919.box),(f35007,t35007,c35007.box),(f2434,t2434,c2434.box),(f2616,t2616,c2616.box),(f2644,t2644,c2644.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check34447 : FifthStrict.CornerKernel.rawCheck f34447 t34447 c34447.box = true := check_of_batch batchCheckOK 0 rfl
theorem area34447 : StrictCut c34447 := physical c34447 f34447 t34447 check34447
theorem check34575 : FifthStrict.CornerKernel.rawCheck f34575 t34575 c34575.box = true := check_of_batch batchCheckOK 1 rfl
theorem area34575 : StrictCut c34575 := physical c34575 f34575 t34575 check34575
theorem check34634 : FifthStrict.CornerKernel.rawCheck f34634 t34634 c34634.box = true := check_of_batch batchCheckOK 2 rfl
theorem area34634 : StrictCut c34634 := physical c34634 f34634 t34634 check34634
theorem check34919 : FifthStrict.CornerKernel.rawCheck f34919 t34919 c34919.box = true := check_of_batch batchCheckOK 3 rfl
theorem area34919 : StrictCut c34919 := physical c34919 f34919 t34919 check34919
theorem check35007 : FifthStrict.CornerKernel.rawCheck f35007 t35007 c35007.box = true := check_of_batch batchCheckOK 4 rfl
theorem area35007 : StrictCut c35007 := physical c35007 f35007 t35007 check35007
theorem check2434 : FifthStrict.CornerKernel.rawCheck f2434 t2434 c2434.box = true := check_of_batch batchCheckOK 5 rfl
theorem area2434 : StrictCut c2434 := physical c2434 f2434 t2434 check2434
theorem check2616 : FifthStrict.CornerKernel.rawCheck f2616 t2616 c2616.box = true := check_of_batch batchCheckOK 6 rfl
theorem area2616 : StrictCut c2616 := physical c2616 f2616 t2616 check2616
theorem check2644 : FifthStrict.CornerKernel.rawCheck f2644 t2644 c2644.box = true := check_of_batch batchCheckOK 7 rfl
theorem area2644 : StrictCut c2644 := physical c2644 f2644 t2644 check2644
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area34447
  · exact area34575
  · exact area34634
  · exact area34919
  · exact area35007
  · exact area2434
  · exact area2616
  · exact area2644
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0693
