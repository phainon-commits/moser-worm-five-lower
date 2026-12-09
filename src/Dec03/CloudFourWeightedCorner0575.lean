import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0575
def c15987 : Cut := ⟨15987,[(61310060517579817,63668139768255964),(313919300246262037,314803579965265592),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-9687242798473938),(1359848396685639,2039772595028458),(-2152720621883098,-1076360310941549)]⟩
def f15987 : AnnotatedLeaf := [⟨⟨26080686202464747,[0, 9, 2, 1, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨19997995922932798,[0, 9, 6, 7, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨6751784960081207,[0, 9, 2, 10, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11077930368227131,[0, 9, 6, 7, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨8149196584222051,[0, 2, 1, 3, 4, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def t15987 : CornerProof.Search := (.branch (2,0) .done (.branch (0,0) (.branch (1,0) .done .done) .done))
def c16039 : Cut := ⟨16039,[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,14148475504056880),(-19717801751941769,-19037877553598949),(-9687242798473938,-8610882487532389),(-17678029156913310,-16318180760227671),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f16039 : AnnotatedLeaf := [⟨⟨52737305983874937,[4, 9, 6, 2, 7, 10, 1, 11, 8]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨1122865201269716,[4, 6, 2, 10, 1, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3659311534609606,[4, 9, 6, 2, 1, 8, 5]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7901045506565363,[6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6637065811608312,[4, 9, 6, 2, 7, 1, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t16039 : CornerProof.Search := (.branch (2,3) (.branch (0,3) .done (.branch (1,3) .done .done)) .done)
def c16056 : Cut := ⟨16056,[(73100456770960552,74279496396298625),(348406209287400683,349290489006404238),(3537118876014220,14148475504056880),(-12918559768513574,-12238635570170754),(-9149062643003164,-8610882487532389),(-15546387002582172,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,0),(-4305441243766195,-1295469440012377)]⟩
def f16056 : AnnotatedLeaf := [⟨⟨19269278122945579,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨14348973104191041,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨730250825300375,[0, 9, 6, 2, 7, 1, 8, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20264085666567633,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨17445006318923305,[0, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t16056 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (1,0) .done .done)) .done)
def c16057 : Cut := ⟨16057,[(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(3537118876014220,14148475504056880),(-13598483966856393,-12918559768513574),(-9149062643003164,-8610882487532389),(-15973504067786348,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,0),(-4305441243766195,-1161946718260097)]⟩
def f16057 : AnnotatedLeaf := [⟨⟨19269278122945579,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨14348973104191041,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨730250825300375,[0, 9, 6, 2, 7, 1, 8, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20264085666567633,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨17445006318923305,[0, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t16057 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (1,0) .done .done)) .done)
def c16125 : Cut := ⟨16125,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,14148475504056880),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f16125 : AnnotatedLeaf := [⟨⟨27412874895362161,[4, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨10277150146343184,[4, 0, 9, 6, 2, 7, 10, 1, 8]⟩,(.cut 3 8 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨10863672444617311,[4, 0, 9, 6, 2, 7, 1, 11, 8]⟩,(.cut 3 8 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨11819214075865842,[4, 0, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨11684682475739436,[4, 0, 6, 2, 7, 10, 1, 11, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 4 true (.side 10 true) .terminal .terminal))⟩]
def t16125 : CornerProof.Search := (.branch (2,0) (.branch (0,0) .done (.branch (1,3) .done .done)) .done)
def c16372 : Cut := ⟨16372,[(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(0,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(12918559768513571,13598483966856391),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-1076360310941549)]⟩
def f16372 : AnnotatedLeaf := [⟨⟨9487724750640008,[2, 7, 10, 3, 8, 5, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨14714021904904745,[0, 2, 7, 10, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨17172384104870982,[0, 9, 2, 7, 3, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨22600458663141204,[0, 9, 6, 2, 7, 10, 3, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨8083004614370994,[0, 9, 2, 7, 10, 11, 8, 5]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t16372 : CornerProof.Search := (.branch (1,0) (.branch (0,3) .done (.branch (2,3) .done .done)) .done)
def c16392 : Cut := ⟨16392,[(0,2358079250676146),(120262041784483484,122030601222490594),(0,10611356628042660),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-5439393586742557,0),(0,6458161865649291)]⟩
def f16392 : AnnotatedLeaf := [⟨⟨14200864268080821,[0, 2, 5, 10, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5957415918511596,[0, 2, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩,⟨⟨22353332915590541,[0, 2, 5, 3, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 5 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩,⟨⟨13283110503836908,[7, 9, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16262870431908066,[0, 8, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩]
def t16392 : CornerProof.Search := (.branch (1,3) .done (.branch (1,0) .done (.branch (0,0) .done .done)))
def c16423 : Cut := ⟨16423,[(61310060517579817,61899580330248853),(84890853024341283,86659412462348393),(4863538454519552,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(5439393586742556,6119317785085375),(-10763603109415486,-9687242798473938),(2719696793371278,3059658892542687),(-2152720621883098,-1614540466412324)]⟩
def f16423 : AnnotatedLeaf := [⟨⟨1065556715867442,[0, 8, 5, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨1929099822734364,[0, 9, 5, 3, 11, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨36125919198569642,[0, 9, 2, 10, 1, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨23968000203368371,[2, 10, 1, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8969018097388115,[0, 9, 2, 10, 3, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t16423 : CornerProof.Search := (.branch (0,3) .done (.branch (1,1) .done (.branch (2,0) .done .done)))
def cuts : List Cut := [c15987,c16039,c16056,c16057,c16125,c16372,c16392,c16423]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f15987,t15987,c15987.box),(f16039,t16039,c16039.box),(f16056,t16056,c16056.box),(f16057,t16057,c16057.box),(f16125,t16125,c16125.box),(f16372,t16372,c16372.box),(f16392,t16392,c16392.box),(f16423,t16423,c16423.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check15987 : FifthStrict.CornerKernel.rawCheck f15987 t15987 c15987.box = true := check_of_batch batchCheckOK 0 rfl
theorem area15987 : StrictCut c15987 := physical c15987 f15987 t15987 check15987
theorem check16039 : FifthStrict.CornerKernel.rawCheck f16039 t16039 c16039.box = true := check_of_batch batchCheckOK 1 rfl
theorem area16039 : StrictCut c16039 := physical c16039 f16039 t16039 check16039
theorem check16056 : FifthStrict.CornerKernel.rawCheck f16056 t16056 c16056.box = true := check_of_batch batchCheckOK 2 rfl
theorem area16056 : StrictCut c16056 := physical c16056 f16056 t16056 check16056
theorem check16057 : FifthStrict.CornerKernel.rawCheck f16057 t16057 c16057.box = true := check_of_batch batchCheckOK 3 rfl
theorem area16057 : StrictCut c16057 := physical c16057 f16057 t16057 check16057
theorem check16125 : FifthStrict.CornerKernel.rawCheck f16125 t16125 c16125.box = true := check_of_batch batchCheckOK 4 rfl
theorem area16125 : StrictCut c16125 := physical c16125 f16125 t16125 check16125
theorem check16372 : FifthStrict.CornerKernel.rawCheck f16372 t16372 c16372.box = true := check_of_batch batchCheckOK 5 rfl
theorem area16372 : StrictCut c16372 := physical c16372 f16372 t16372 check16372
theorem check16392 : FifthStrict.CornerKernel.rawCheck f16392 t16392 c16392.box = true := check_of_batch batchCheckOK 6 rfl
theorem area16392 : StrictCut c16392 := physical c16392 f16392 t16392 check16392
theorem check16423 : FifthStrict.CornerKernel.rawCheck f16423 t16423 c16423.box = true := check_of_batch batchCheckOK 7 rfl
theorem area16423 : StrictCut c16423 := physical c16423 f16423 t16423 check16423
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area15987
  · exact area16039
  · exact area16056
  · exact area16057
  · exact area16125
  · exact area16372
  · exact area16392
  · exact area16423
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0575
