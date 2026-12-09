import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0880
def c31321 : Cut := ⟨31321,[(61310060517579817,66026219018932111),(336026293221350912,337794852659358022),(0,14148475504056880),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f31321 : AnnotatedLeaf := [⟨⟨11449531452738319,[0, 2, 7, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨16308279110058136,[0, 9, 2, 7, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨28004551040992257,[0, 9, 2, 7, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14053830603331241,[0, 2, 7, 1, 11, 3, 8, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨2241401830807980,[0, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t31321 : CornerProof.Search := (.branch (2,0) .done (.branch (1,0) (.branch (0,1) (.branch (0,0) .done (.branch (0,3) .done .done)) .done) .done))
def c31935 : Cut := ⟨31935,[(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,10611356628042660),(0,1359848396685639),(-8610882487532389,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,0)]⟩
def f31935 : AnnotatedLeaf := [⟨⟨34872849348765054,[0, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9051273345140611,[0, 6, 2, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1458383083820059,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12230018874816881,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨14445069385385329,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t31935 : CornerProof.Search := (.branch (2,0) (.branch (0,0) (.branch (1,0) .done (.branch (1,1) (.branch (0,3) .done .done) .done)) .done) .done)
def c31979 : Cut := ⟨31979,[(64847179393594037,66026219018932111),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f31979 : AnnotatedLeaf := [⟨⟨21177869345610433,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨20121151934803623,[0, 6, 2, 7, 10, 1, 8, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨17560643913489807,[0, 9, 6, 2, 7, 1, 3, 8, 4, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨7356107645810524,[0, 9, 6, 2, 7, 10, 11, 4, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨5841821198213546,[0, 9, 6, 2, 7, 10, 1, 3, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t31979 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) .done (.branch (1,3) (.branch (0,3) .done (.branch (2,0) .done .done)) .done)))
def c32020 : Cut := ⟨32020,[(63668139768255964,66026219018932111),(339563412097365133,343100530973379353),(0,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f32020 : AnnotatedLeaf := [⟨⟨30334459989577926,[0, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13111618402000629,[0, 9, 2, 7, 1, 3, 8, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨8074420185103478,[2, 7, 10, 1, 5, 0, 9]⟩,(.rotate 4 .terminal)⟩,⟨⟨1191518578392510,[0, 9, 2, 7, 1, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨19345576882853391,[0, 9, 2, 7, 10, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t32020 : CornerProof.Search := (.branch (0,3) .done (.branch (1,0) (.branch (0,0) .done (.branch (2,3) (.branch (1,1) .done .done) .done)) .done))
def c32290 : Cut := ⟨32290,[(66026219018932111,68384298269608258),(88427971900355503,99039328528398163),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-5381801554707744,-4305441243766195),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-1076360310941549,0)]⟩
def f32290 : AnnotatedLeaf := [⟨⟨19674085940862830,[0, 8, 5, 3, 4]⟩,.terminal⟩,⟨⟨6557276005384550,[0, 8, 5, 3, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨5451878861946320,[0, 9, 5, 1, 11, 7]⟩,(.rotate 5 .terminal)⟩,⟨⟨25115542032119534,[0, 2, 10, 3, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15258811197614700,[0, 9, 2, 10, 1, 11, 7]⟩,(.rotate 6 .terminal)⟩]
def t32290 : CornerProof.Search := (.branch (0,0) (.branch (1,0) .done (.branch (2,0) (.branch (0,1) (.branch (0,3) .done .done) .done) .done)) .done)
def c32516 : Cut := ⟨32516,[(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(-1359848396685640,0),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]⟩
def f32516 : AnnotatedLeaf := [⟨⟨4922943114406916,[0, 9, 8, 2, 5, 3, 1, 4, 7, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨3940491215359403,[0, 2, 10, 1, 4, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨29493707373174799,[0, 9, 8, 2, 5, 1, 11, 4, 7, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨12613027973117957,[0, 8, 2, 10, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21087424361868858,[0, 9, 8, 2, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 1 6 true (.side 10 true) (.cut 0 4 true (.side 10 true) .terminal .terminal) .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t32516 : CornerProof.Search := (.branch (0,0) (.branch (1,3) .done (.branch (0,3) (.branch (1,0) .done (.branch (2,3) .done .done)) .done)) .done)
def c32603 : Cut := ⟨32603,[(14148475504056880,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(5439393586742556,8159090380113834),(2152720621883097,4305441243766194),(0,1359848396685639),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]⟩
def f32603 : AnnotatedLeaf := [⟨⟨2489820172570775,[0, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨3672469543183777,[9, 2, 3, 1, 6, 4, 7]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨24656681243497729,[0, 8, 1, 6, 4]⟩,.terminal⟩,⟨⟨35826030083643812,[0, 8, 3, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨5412592995031840,[0, 2, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩]
def t32603 : CornerProof.Search := (.branch (0,0) .done (.branch (0,1) .done (.branch (0,3) .done (.branch (1,0) (.branch (2,0) .done .done) .done))))
def c32629 : Cut := ⟨32629,[(63668139768255964,66026219018932111),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-9687242798473938,-9149062643003164),(1359848396685639,2719696793371278),(-2690900777353873,-2152720621883098)]⟩
def f32629 : AnnotatedLeaf := [⟨⟨436985136097902,[0, 9, 2, 1, 6, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨979923758363220,[0, 9, 8, 1, 3, 6, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨19717214552905136,[0, 9, 2, 10, 1, 3, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14838461910919293,[0, 9, 2, 10, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨36085008679642382,[0, 9, 7, 8, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t32629 : CornerProof.Search := (.branch (2,0) .done (.branch (2,1) .done (.branch (2,3) .done (.branch (1,3) .done (.branch (1,0) .done .done)))))
def cuts : List Cut := [c31321,c31935,c31979,c32020,c32290,c32516,c32603,c32629]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f31321,t31321,c31321.box),(f31935,t31935,c31935.box),(f31979,t31979,c31979.box),(f32020,t32020,c32020.box),(f32290,t32290,c32290.box),(f32516,t32516,c32516.box),(f32603,t32603,c32603.box),(f32629,t32629,c32629.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check31321 : FifthStrict.CornerKernel.rawCheck f31321 t31321 c31321.box = true := check_of_batch batchCheckOK 0 rfl
theorem area31321 : StrictCut c31321 := physical c31321 f31321 t31321 check31321
theorem check31935 : FifthStrict.CornerKernel.rawCheck f31935 t31935 c31935.box = true := check_of_batch batchCheckOK 1 rfl
theorem area31935 : StrictCut c31935 := physical c31935 f31935 t31935 check31935
theorem check31979 : FifthStrict.CornerKernel.rawCheck f31979 t31979 c31979.box = true := check_of_batch batchCheckOK 2 rfl
theorem area31979 : StrictCut c31979 := physical c31979 f31979 t31979 check31979
theorem check32020 : FifthStrict.CornerKernel.rawCheck f32020 t32020 c32020.box = true := check_of_batch batchCheckOK 3 rfl
theorem area32020 : StrictCut c32020 := physical c32020 f32020 t32020 check32020
theorem check32290 : FifthStrict.CornerKernel.rawCheck f32290 t32290 c32290.box = true := check_of_batch batchCheckOK 4 rfl
theorem area32290 : StrictCut c32290 := physical c32290 f32290 t32290 check32290
theorem check32516 : FifthStrict.CornerKernel.rawCheck f32516 t32516 c32516.box = true := check_of_batch batchCheckOK 5 rfl
theorem area32516 : StrictCut c32516 := physical c32516 f32516 t32516 check32516
theorem check32603 : FifthStrict.CornerKernel.rawCheck f32603 t32603 c32603.box = true := check_of_batch batchCheckOK 6 rfl
theorem area32603 : StrictCut c32603 := physical c32603 f32603 t32603 check32603
theorem check32629 : FifthStrict.CornerKernel.rawCheck f32629 t32629 c32629.box = true := check_of_batch batchCheckOK 7 rfl
theorem area32629 : StrictCut c32629 := physical c32629 f32629 t32629 check32629
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area31321
  · exact area31935
  · exact area31979
  · exact area32020
  · exact area32290
  · exact area32516
  · exact area32603
  · exact area32629
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0880
