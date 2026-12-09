import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0185
def c20801 : Cut := ⟨20801,[(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-9518938776799475,-8839014578456656),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f20801 : AnnotatedLeaf := [⟨⟨42374719212364032,[0, 6, 1, 7, 8]⟩,.terminal⟩,⟨⟨19990971083273728,[0, 6, 1, 7, 4]⟩,.terminal⟩,⟨⟨9691903742290176,[0, 6, 1, 4, 8]⟩,.terminal⟩]
def t20801 : CornerProof.Search := (.branch (0,1) (.branch (1,0) (.branch (1,3) (.branch (0,0) .done (.branch (1,1) .done .done)) .done) .done) .done)
def c21089 : Cut := ⟨21089,[(63668139768255964,66026219018932111),(91965090776369723,95502209652383943),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]⟩
def f21089 : AnnotatedLeaf := [⟨⟨48584062598280192,[3, 4, 12, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨10618255003560704,[4, 0, 9, 2, 10, 1, 3]⟩,.terminal⟩,⟨⟨12855276436087040,[0, 8, 2, 10, 1, 3, 4]⟩,.terminal⟩]
def t21089 : CornerProof.Search := (.branch (0,1) (.branch (2,1) .done (.branch (1,1) .done (.branch (1,0) .done (.branch (0,0) .done .done)))) .done)
def c21666 : Cut := ⟨21666,[(61310060517579817,63668139768255964),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(9518938776799473,10878787173485113),(-11839963420357035,-11301783264886261),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f21666 : AnnotatedLeaf := [⟨⟨33337122792395264,[1, 5, 12, 0, 9, 6, 2, 7]⟩,.terminal⟩,⟨⟨36486125903261952,[1, 4, 12, 0, 9, 2, 7]⟩,.terminal⟩,⟨⟨2234345342270720,[7, 1, 11, 5, 4, 12, 0]⟩,.terminal⟩]
def t21666 : CornerProof.Search := (.branch (0,3) .done (.branch (1,0) (.branch (0,0) .done (.branch (2,0) .done (.branch (1,3) .done .done))) .done))
def c27213 : Cut := ⟨27213,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-8610882487532389,-7534522176590841),(-8159090380113836,-6799241983428197),(-9687242798473938,-8610882487532389),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]⟩
def f27213 : AnnotatedLeaf := [⟨⟨7196084805446400,[0, 6, 2, 7, 1, 12]⟩,.terminal⟩,⟨⟨45959936318888448,[6, 2, 7, 1, 8, 4, 12, 0]⟩,.terminal⟩,⟨⟨18901572913593088,[6, 2, 7, 1, 11, 5, 12, 0]⟩,.terminal⟩]
def t27213 : CornerProof.Search := (.branch (2,1) (.branch (1,1) .done (.branch (0,3) .done (.branch (1,3) (.branch (1,0) .done .done) .done))) .done)
def c32305 : Cut := ⟨32305,[(0,2358079250676146),(120262041784483484,122030601222490594),(5305678314021330,10611356628042660),(-14278408165199213,-13598483966856393),(8610882487532388,9149062643003162),(-13598483966856393,-12238635570170754),(10763603109415485,11301783264886259),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]⟩
def f32305 : AnnotatedLeaf := [⟨⟨25517329051780608,[7, 0, 2, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨19337045217989888,[7, 0, 2, 3, 10, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨27203219768157440,[7, 9, 2, 3, 10, 1, 11, 6, 4]⟩,.terminal⟩]
def t32305 : CornerProof.Search := (.branch (0,1) .done (.branch (1,1) (.branch (2,0) (.branch (1,0) .done (.branch (2,1) .done .done)) .done) .done))
def c542 : Cut := ⟨542,[(0,1179039625338073),(121146321503487039,122030601222490594),(0,3537118876014220),(-16318180760227671,-14958332363542032),(10225422953944710,10763603109415485),(-12238635570170754,-10878787173485114),(11301783264886259,11839963420357033),(-4079545190056918,-2719696793371279),(3054780818606301,4305441243766194)]⟩
def f542 : AnnotatedLeaf := [⟨⟨32968561812410368,[7, 12, 9, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 4 9 true (.side 10 true) (.cut 0 4 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨20919810130635520,[7, 0, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨8855933257961216,[7, 12, 9, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨9313288836920832,[6, 4, 7, 12, 0, 2, 5, 10, 1]⟩,(.cut 1 6 true (.side 7 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) .terminal)⟩]
def t542 : CornerProof.Search := (.branch (1,1) .done (.branch (2,3) (.branch (0,3) (.branch (0,1) (.branch (1,3) .done .done) .done) .done) .done))
def c709 : Cut := ⟨709,[(58951981266903670,61310060517579817),(210458573122846097,211342852841849652),(0,3537118876014220),(10198862975142293,10878787173485113),(-6449313193101434,-4305441243766195),(1359848396685639,2719696793371278),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,0)]⟩
def f709 : AnnotatedLeaf := [⟨⟨25568026309791488,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨1301314171057152,[0, 2, 8, 1, 6]⟩,.terminal⟩,⟨⟨40546382756333312,[6, 0, 7, 2, 8, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4641870800745984,[2, 1, 3, 4, 6, 0]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩]
def t709 : CornerProof.Search := (.branch (0,0) .done (.branch (1,3) (.branch (1,1) (.branch (0,3) .done (.branch (0,1) .done .done)) .done) .done))
def c710 : Cut := ⟨710,[(58951981266903670,61310060517579817),(210458573122846097,211342852841849652),(0,3537118876014220),(10198862975142293,10878787173485113),(-6203811529062333,-4305441243766195),(1359848396685639,2719696793371278),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,0)]⟩
def f710 : AnnotatedLeaf := [⟨⟨25568026309791488,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨1301314171057152,[0, 2, 8, 1, 6]⟩,.terminal⟩,⟨⟨40546382756333312,[6, 0, 7, 2, 8, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4641870800745984,[2, 1, 3, 4, 6, 0]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩]
def t710 : CornerProof.Search := (.branch (0,0) .done (.branch (1,3) (.branch (1,1) (.branch (0,3) .done (.branch (1,0) .done .done)) .done) .done))
def cuts : List Cut := [c20801,c21089,c21666,c27213,c32305,c542,c709,c710]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f20801,t20801,c20801.box),(f21089,t21089,c21089.box),(f21666,t21666,c21666.box),(f27213,t27213,c27213.box),(f32305,t32305,c32305.box),(f542,t542,c542.box),(f709,t709,c709.box),(f710,t710,c710.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check20801 : FifthStrict.CornerKernel.rawCheck f20801 t20801 c20801.box = true := check_of_batch batchCheckOK 0 rfl
theorem area20801 : StrictCut c20801 := physical c20801 f20801 t20801 check20801
theorem check21089 : FifthStrict.CornerKernel.rawCheck f21089 t21089 c21089.box = true := check_of_batch batchCheckOK 1 rfl
theorem area21089 : StrictCut c21089 := physical c21089 f21089 t21089 check21089
theorem check21666 : FifthStrict.CornerKernel.rawCheck f21666 t21666 c21666.box = true := check_of_batch batchCheckOK 2 rfl
theorem area21666 : StrictCut c21666 := physical c21666 f21666 t21666 check21666
theorem check27213 : FifthStrict.CornerKernel.rawCheck f27213 t27213 c27213.box = true := check_of_batch batchCheckOK 3 rfl
theorem area27213 : StrictCut c27213 := physical c27213 f27213 t27213 check27213
theorem check32305 : FifthStrict.CornerKernel.rawCheck f32305 t32305 c32305.box = true := check_of_batch batchCheckOK 4 rfl
theorem area32305 : StrictCut c32305 := physical c32305 f32305 t32305 check32305
theorem check542 : FifthStrict.CornerKernel.rawCheck f542 t542 c542.box = true := check_of_batch batchCheckOK 5 rfl
theorem area542 : StrictCut c542 := physical c542 f542 t542 check542
theorem check709 : FifthStrict.CornerKernel.rawCheck f709 t709 c709.box = true := check_of_batch batchCheckOK 6 rfl
theorem area709 : StrictCut c709 := physical c709 f709 t709 check709
theorem check710 : FifthStrict.CornerKernel.rawCheck f710 t710 c710.box = true := check_of_batch batchCheckOK 7 rfl
theorem area710 : StrictCut c710 := physical c710 f710 t710 check710
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area20801
  · exact area21089
  · exact area21666
  · exact area27213
  · exact area32305
  · exact area542
  · exact area709
  · exact area710
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0185
