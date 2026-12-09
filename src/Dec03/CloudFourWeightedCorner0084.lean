import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0084
def c2487 : Cut := ⟨2487,[(2358079250676146,4716158501352293),(122030601222490594,123799160660497704),(3537118876014220,10611356628042660),(-16318180760227671,-14958332363542032),(10225422953944710,10763603109415485),(-16318180760227671,-10878787173485114),(11839963420357033,12378143575827807),(-5439393586742557,0),(2152720621883097,4305441243766194)]⟩
def f2487 : AnnotatedLeaf := [⟨⟨7938680827643403,[4, 7, 0, 2, 10, 1, 11, 6]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14510800697399766,[0, 2, 1, 11, 6, 4, 7, 12]⟩,(.cut 3 7 true (.side 6 true) .terminal .terminal)⟩,⟨⟨36449973295827686,[4, 7, 12, 0, 2, 5, 10, 1, 11, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨13158139217057079,[4, 7, 9, 10, 1, 11, 6]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩]
def t2487 : CornerProof.Search := (.branch (2,3) .done .done)
def c2507 : Cut := ⟨2507,[(0,9432317002704587),(134410517288540364,137947636164554584),(0,14148475504056880),(0,1359848396685639),(5381801554707742,6458161865649291),(-2719696793371279,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]⟩
def f2507 : AnnotatedLeaf := [⟨⟨964868261817642,[0, 8, 3, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨786483130535693,[9, 8, 3, 1, 4, 7]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨69168659104261884,[8, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨1137583541312715,[8, 3, 1, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal .terminal)⟩]
def t2507 : CornerProof.Search := (.branch (1,3) .done .done)
def c2535 : Cut := ⟨2535,[(63668139768255964,66026219018932111),(212227132560853208,215764251436867428),(7074237752028440,8842797190035550),(17678029156913308,19037877553598947),(-7534522176590841,-6458161865649292),(9518938776799473,10878787173485113),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]⟩
def f2535 : AnnotatedLeaf := [⟨⟨7009880771338782,[0, 9, 7, 8, 10, 3, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨13109235444256559,[0, 9, 7, 8, 3, 11, 6]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨21500856536630295,[0, 9, 7, 8, 3, 11, 6, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨30437621285702298,[0, 9, 7, 8, 10, 3, 11, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t2535 : CornerProof.Search := (.branch (2,3) .done .done)
def c2581 : Cut := ⟨2581,[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-1359848396685640,0),(-3229080932824647,-2152720621883098),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-679924198342820,0),(-1076360310941549,0)]⟩
def f2581 : AnnotatedLeaf := [⟨⟨12973372462047722,[2, 7, 10, 1, 11, 4, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨46532199554322348,[2, 7, 10, 1, 11, 3, 4, 12, 0, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨6503964345054742,[2, 7, 10, 1, 4, 0, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨6048057676503122,[0, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t2581 : CornerProof.Search := (.branch (1,1) .done .done)
def c2608 : Cut := ⟨2608,[(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-16318180760227671,-10878787173485114),(15069044353181679,16145404664123228),(-10878787173485114,0),(0,8610882487532388)]⟩
def f2608 : AnnotatedLeaf := [⟨⟨4504740010853740,[5, 9, 7, 1, 11]⟩,.terminal⟩,⟨⟨18575471939039360,[7, 1, 5, 12, 0]⟩,.terminal⟩,⟨⟨16503159737824840,[9, 7, 10, 1, 5]⟩,.terminal⟩,⟨⟨32474222350209994,[5, 0, 7, 10, 1, 11]⟩,(.cut 0 2 true (.side 0 true) .terminal .terminal)⟩]
def t2608 : CornerProof.Search := (.branch (2,1) .done .done)
def c2609 : Cut := ⟨2609,[(0,9432317002704587),(313035020527258482,314803579965265592),(0,14148475504056880),(-20397725950284588,-19717801751941769),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,6458161865649291)]⟩
def f2609 : AnnotatedLeaf := [⟨⟨10832426819858158,[4, 2, 7, 10, 1, 11]⟩,(.cut 0 2 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10290399221753350,[2, 7, 1, 11, 8, 4, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨29083572409798054,[2, 7, 10, 1, 11, 5]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21851195586518373,[5, 2, 7, 10, 1, 8]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩]
def t2609 : CornerProof.Search := (.branch (2,0) .done .done)
def c2646 : Cut := ⟨2646,[(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(0,14148475504056880),(10878787173485113,16318180760227669),(-4305441243766195,0),(0,5439393586742556),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]⟩
def f2646 : AnnotatedLeaf := [⟨⟨4411299541957839,[0, 9, 2, 1, 3, 5]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16896335514509331,[2, 10, 1, 3, 5, 0]⟩,(.rotate 5 .terminal)⟩,⟨⟨4681872348805744,[0, 2, 1, 3, 5, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨46068086632655020,[0, 2, 1, 3, 4]⟩,.terminal⟩]
def t2646 : CornerProof.Search := (.branch (0,1) .done .done)
def c2650 : Cut := ⟨2650,[(61310060517579817,63668139768255964),(325414936593308252,339563412097365133),(1768559438007110,3537118876014220),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(6799241983428195,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]⟩
def f2650 : AnnotatedLeaf := [⟨⟨19076396065530714,[2, 7, 10, 1, 5, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨18563339799540636,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.rotate 7 .terminal)⟩,⟨⟨7320257760477298,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨27097600412379286,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t2650 : CornerProof.Search := (.branch (1,3) .done .done)
def cuts : List Cut := [c2487,c2507,c2535,c2581,c2608,c2609,c2646,c2650]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f2487,t2487,c2487.box),(f2507,t2507,c2507.box),(f2535,t2535,c2535.box),(f2581,t2581,c2581.box),(f2608,t2608,c2608.box),(f2609,t2609,c2609.box),(f2646,t2646,c2646.box),(f2650,t2650,c2650.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check2487 : FifthStrict.CornerKernel.rawCheck f2487 t2487 c2487.box = true := check_of_batch batchCheckOK 0 rfl
theorem area2487 : StrictCut c2487 := physical c2487 f2487 t2487 check2487
theorem check2507 : FifthStrict.CornerKernel.rawCheck f2507 t2507 c2507.box = true := check_of_batch batchCheckOK 1 rfl
theorem area2507 : StrictCut c2507 := physical c2507 f2507 t2507 check2507
theorem check2535 : FifthStrict.CornerKernel.rawCheck f2535 t2535 c2535.box = true := check_of_batch batchCheckOK 2 rfl
theorem area2535 : StrictCut c2535 := physical c2535 f2535 t2535 check2535
theorem check2581 : FifthStrict.CornerKernel.rawCheck f2581 t2581 c2581.box = true := check_of_batch batchCheckOK 3 rfl
theorem area2581 : StrictCut c2581 := physical c2581 f2581 t2581 check2581
theorem check2608 : FifthStrict.CornerKernel.rawCheck f2608 t2608 c2608.box = true := check_of_batch batchCheckOK 4 rfl
theorem area2608 : StrictCut c2608 := physical c2608 f2608 t2608 check2608
theorem check2609 : FifthStrict.CornerKernel.rawCheck f2609 t2609 c2609.box = true := check_of_batch batchCheckOK 5 rfl
theorem area2609 : StrictCut c2609 := physical c2609 f2609 t2609 check2609
theorem check2646 : FifthStrict.CornerKernel.rawCheck f2646 t2646 c2646.box = true := check_of_batch batchCheckOK 6 rfl
theorem area2646 : StrictCut c2646 := physical c2646 f2646 t2646 check2646
theorem check2650 : FifthStrict.CornerKernel.rawCheck f2650 t2650 c2650.box = true := check_of_batch batchCheckOK 7 rfl
theorem area2650 : StrictCut c2650 := physical c2650 f2650 t2650 check2650
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area2487
  · exact area2507
  · exact area2535
  · exact area2581
  · exact area2608
  · exact area2609
  · exact area2646
  · exact area2650
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0084
