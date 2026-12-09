import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0628
def c31091 : Cut := ⟨31091,[(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(5305678314021330,6189958033024885),(-2719696793371279,-2039772595028460),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-1359848396685640,-1019886297514230),(-1076360310941549,-538180155470775)]⟩
def f31091 : AnnotatedLeaf := [⟨⟨10836963648868807,[2, 7, 10, 1, 11, 8, 4, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩,⟨⟨6575309715329234,[2, 10, 1, 11, 5, 0, 9]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8225077698314819,[4, 0, 6, 2, 10, 1, 11]⟩,.terminal⟩,⟨⟨13987072845334803,[2, 1, 11, 8, 5, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨13691321673978165,[2, 7, 1, 11, 5, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨18741848456102105,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t31091 : CornerProof.Search := (.branch (2,3) (.branch (0,1) (.branch (1,0) .done .done) .done) .done)
def c31104 : Cut := ⟨31104,[(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-19037877553598949,-18357953355256130),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f31104 : AnnotatedLeaf := [⟨⟨9329315588509483,[9, 7, 10, 1, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7292748563587227,[7, 1, 11, 4, 12, 2]⟩,.terminal⟩,⟨⟨18371976339874239,[9, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨14383943173364749,[5, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10674635121940965,[2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨12004975250651270,[2, 7, 10, 1, 11, 8, 5, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t31104 : CornerProof.Search := (.branch (1,0) (.branch (0,0) .done (.branch (2,1) .done .done)) .done)
def c31127 : Cut := ⟨31127,[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,3537118876014220),(-19037877553598949,-16318180760227671),(0,2152720621883097),(-16318180760227671,-13598483966856393),(-3467315588505022,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f31127 : AnnotatedLeaf := [⟨⟨14997774003356390,[4, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17221528211032296,[4, 9, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8061484774171244,[4, 0, 2, 10, 1, 11, 8]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6467639103057580,[4, 6, 2, 10, 1, 11, 8]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16956183254424091,[4, 0, 6, 2, 10, 1, 5]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨8352984691886333,[4, 9, 2, 1, 11, 8]⟩,(.rotate 2 .terminal)⟩]
def t31127 : CornerProof.Search := (.branch (0,0) .done (.branch (0,3) .done (.branch (2,0) .done .done)))
def c31145 : Cut := ⟨31145,[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(1768559438007110,3537118876014220),(-8159090380113836,-6799241983428197),(-2152720621883098,0),(-10878787173485114,-9518938776799475),(-3229080932824647,-170997714683585),(-4079545190056918,-3399620991714099),(0,1076360310941548)]⟩
def f31145 : AnnotatedLeaf := [⟨⟨20529404105715887,[0, 6, 2, 1, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨8054195491954476,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨3939832180544823,[0, 9, 2, 1, 11, 8, 5, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨20846128432450799,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨9003007304207835,[0, 9, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨9685026523054112,[0, 2, 10, 1, 8, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t31145 : CornerProof.Search := (.branch (2,0) .done (.branch (1,3) .done (.branch (0,0) .done .done)))
def c31242 : Cut := ⟨31242,[(61310060517579817,62489100142917890),(334257733783343802,335142013502347357),(0,7074237752028440),(3399620991714097,3739583090885507),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,0)]⟩
def f31242 : AnnotatedLeaf := [⟨⟨2894509888496088,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨10038100241081962,[0, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1039136223591819,[0, 9, 2, 7, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨34521291153429656,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨11337782169341480,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨12226774361986928,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t31242 : CornerProof.Search := (.branch (1,3) .done (.branch (0,1) .done (.branch (1,0) .done .done)))
def c31257 : Cut := ⟨31257,[(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(0,10611356628042660),(4759469388399736,5439393586742556),(-6458161865649292,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]⟩
def f31257 : AnnotatedLeaf := [⟨⟨9236151820681524,[0, 6, 2, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7406853781473024,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨22170636672685534,[0, 9, 6, 2, 10, 1, 4, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3396774233757614,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨13662649826857935,[0, 9, 6, 2, 1, 11, 8, 4, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨16184527702472302,[0, 6, 2, 1, 3, 4, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t31257 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (2,3) .done .done) .done))
def c31401 : Cut := ⟨31401,[(66026219018932111,70742377520284405),(309497901651244261,311266461089251372),(3537118876014220,14148475504056880),(10878787173485113,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(0,5439393586742556),(-2152720621883098,0)]⟩
def f31401 : AnnotatedLeaf := [⟨⟨6902332873692017,[2, 10, 11, 5, 0, 9]⟩,(.rotate 1 .terminal)⟩,⟨⟨10060707652654916,[0, 2, 10, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3634889486607895,[0, 2, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨17003396598060657,[2, 10, 11, 5, 4, 0]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨26663086950475093,[0, 9, 7, 1, 3, 5, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨7793180476437356,[0, 6, 7, 1, 3, 5, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩]
def t31401 : CornerProof.Search := (.branch (0,3) (.branch (0,0) (.branch (1,3) .done .done) .done) .done)
def c31430 : Cut := ⟨31430,[(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-2152720621883098,0)]⟩
def f31430 : AnnotatedLeaf := [⟨⟨6127254580667827,[2, 7, 1, 4, 12, 0, 9, 6]⟩,(.cut 2 6 true (.side 4 true) .terminal .terminal)⟩,⟨⟨7239380028779629,[0, 9, 6, 2, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13958633140161281,[0, 2, 7, 10, 11, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨25948887288585749,[0, 9, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14831755366533701,[2, 7, 10, 11, 4, 12, 0, 9, 6]⟩,(.cut 2 6 true (.side 11 true) .terminal (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩,⟨⟨3951683633199746,[0, 2, 1, 4, 5, 12]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩]
def t31430 : CornerProof.Search := (.branch (0,3) .done (.branch (1,1) (.branch (0,0) .done .done) .done))
def cuts : List Cut := [c31091,c31104,c31127,c31145,c31242,c31257,c31401,c31430]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f31091,t31091,c31091.box),(f31104,t31104,c31104.box),(f31127,t31127,c31127.box),(f31145,t31145,c31145.box),(f31242,t31242,c31242.box),(f31257,t31257,c31257.box),(f31401,t31401,c31401.box),(f31430,t31430,c31430.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check31091 : FifthStrict.CornerKernel.rawCheck f31091 t31091 c31091.box = true := check_of_batch batchCheckOK 0 rfl
theorem area31091 : StrictCut c31091 := physical c31091 f31091 t31091 check31091
theorem check31104 : FifthStrict.CornerKernel.rawCheck f31104 t31104 c31104.box = true := check_of_batch batchCheckOK 1 rfl
theorem area31104 : StrictCut c31104 := physical c31104 f31104 t31104 check31104
theorem check31127 : FifthStrict.CornerKernel.rawCheck f31127 t31127 c31127.box = true := check_of_batch batchCheckOK 2 rfl
theorem area31127 : StrictCut c31127 := physical c31127 f31127 t31127 check31127
theorem check31145 : FifthStrict.CornerKernel.rawCheck f31145 t31145 c31145.box = true := check_of_batch batchCheckOK 3 rfl
theorem area31145 : StrictCut c31145 := physical c31145 f31145 t31145 check31145
theorem check31242 : FifthStrict.CornerKernel.rawCheck f31242 t31242 c31242.box = true := check_of_batch batchCheckOK 4 rfl
theorem area31242 : StrictCut c31242 := physical c31242 f31242 t31242 check31242
theorem check31257 : FifthStrict.CornerKernel.rawCheck f31257 t31257 c31257.box = true := check_of_batch batchCheckOK 5 rfl
theorem area31257 : StrictCut c31257 := physical c31257 f31257 t31257 check31257
theorem check31401 : FifthStrict.CornerKernel.rawCheck f31401 t31401 c31401.box = true := check_of_batch batchCheckOK 6 rfl
theorem area31401 : StrictCut c31401 := physical c31401 f31401 t31401 check31401
theorem check31430 : FifthStrict.CornerKernel.rawCheck f31430 t31430 c31430.box = true := check_of_batch batchCheckOK 7 rfl
theorem area31430 : StrictCut c31430 := physical c31430 f31430 t31430 check31430
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area31091
  · exact area31104
  · exact area31127
  · exact area31145
  · exact area31242
  · exact area31257
  · exact area31401
  · exact area31430
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0628
