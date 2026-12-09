import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0836
def c11899 : Cut := ⟨11899,[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-8159090380113836,-5439393586742557),(-2152720621883098,0),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f11899 : AnnotatedLeaf := [⟨⟨22611954754294474,[0, 2, 7, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨23823113494633151,[0, 2, 1, 11, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨14675711562999780,[0, 2, 7, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨10946814226000529,[2, 7, 10, 1, 5, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t11899 : CornerProof.Search := (.branch (1,0) (.branch (2,1) (.branch (0,0) .done (.branch (0,3) .done (.branch (0,1) .done .done))) .done) .done)
def c11934 : Cut := ⟨11934,[(60131020892241743,61310060517579817),(328952055469322472,330720614907329582),(3537118876014220,5305678314021330),(-5439393586742557,-4759469388399738),(-1479995427544631,-1345450388676937),(-9518938776799475,-8159090380113836),(-3229080932824647,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]⟩
def f11934 : AnnotatedLeaf := [⟨⟨45635786464711697,[0, 9, 6, 2, 10, 1, 11, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨16129133266755929,[5, 12, 0, 9, 6, 2, 1, 11]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨10233754325024970,[0, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨58919981435338,[0, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t11934 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (0,3) (.branch (1,3) (.branch (1,1) .done .done) .done) .done) .done))
def c11950 : Cut := ⟨11950,[(61310060517579817,63668139768255964),(208690013684838987,210458573122846097),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(6799241983428195,8159090380113834),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f11950 : AnnotatedLeaf := [⟨⟨2988347824186192,[0, 7, 2, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨31156190164294866,[0, 9, 7, 8, 10, 3, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨16980983876068694,[0, 9, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20932072173378182,[0, 9, 7, 8, 10, 1, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t11950 : CornerProof.Search := (.branch (0,1) .done (.branch (1,0) .done (.branch (2,0) (.branch (0,0) (.branch (1,3) .done .done) .done) .done)))
def c11951 : Cut := ⟨11951,[(61310060517579817,63668139768255964),(208690013684838987,210458573122846097),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(6799241983428195,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f11951 : AnnotatedLeaf := [⟨⟨2988347824186192,[0, 7, 2, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨31156190164294866,[0, 9, 7, 8, 10, 3, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨16980983876068694,[0, 9, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20932072173378182,[0, 9, 7, 8, 10, 1, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t11951 : CornerProof.Search := (.branch (0,1) .done (.branch (1,0) .done (.branch (2,0) (.branch (0,0) (.branch (1,3) .done .done) .done) .done)))
def c12025 : Cut := ⟨12025,[(61310060517579817,63668139768255964),(313035020527258482,314803579965265592),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-11839963420357035,-10763603109415486),(1359848396685639,2039772595028458),(-2152720621883098,-1076360310941549)]⟩
def f12025 : AnnotatedLeaf := [⟨⟨13061644659095475,[0, 9, 2, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨9766417809305367,[0, 9, 6, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20518302480432840,[0, 9, 6, 7, 1, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨28711229089094253,[0, 9, 2, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t12025 : CornerProof.Search := (.branch (2,0) .done (.branch (2,3) (.branch (0,0) (.branch (0,3) .done (.branch (1,0) .done .done)) .done) .done))
def c12028 : Cut := ⟨12028,[(61310060517579817,63668139768255964),(314803579965265592,316572139403272702),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-11839963420357035,-10763603109415486),(1359848396685639,2039772595028458),(-2152720621883098,-1076360310941549)]⟩
def f12028 : AnnotatedLeaf := [⟨⟨9948111258792895,[0, 9, 2, 1, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨5077197104194425,[0, 9, 2, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨9955538523248188,[0, 9, 2, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨47076747151692426,[0, 9, 6, 7, 3, 5, 12]⟩,(.rotate 4 .terminal)⟩]
def t12028 : CornerProof.Search := (.branch (0,0) (.branch (2,0) .done (.branch (1,1) .done (.branch (1,0) .done (.branch (1,3) .done .done)))) .done)
def c12089 : Cut := ⟨12089,[(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]⟩
def f12089 : AnnotatedLeaf := [⟨⟨1999600830625486,[0, 9, 6, 2, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨7938243085697865,[0, 9, 6, 2, 10, 1, 11, 3, 8, 5]⟩,(.cut 3 8 true (.side 10 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨54430221748312685,[0, 9, 6, 2, 10, 11, 1, 4, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩,⟨⟨7689528373291898,[0, 6, 2, 10, 1, 4, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t12089 : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) .done (.branch (2,0) (.branch (0,0) (.branch (0,3) .done .done) .done) .done)))
def c12103 : Cut := ⟨12103,[(66026219018932111,68384298269608258),(314803579965265592,318340698841279812),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-5381801554707744),(9518938776799473,10878787173485113),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f12103 : AnnotatedLeaf := [⟨⟨9392707599016688,[0, 9, 2, 1, 3, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨52780982541579522,[7, 1, 3, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨6360791087344185,[0, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3523112809987539,[0, 9, 2, 10, 1, 3, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩]
def t12103 : CornerProof.Search := (.branch (2,0) .done (.branch (0,3) (.branch (0,1) (.branch (0,0) (.branch (1,3) .done .done) .done) .done) .done))
def cuts : List Cut := [c11899,c11934,c11950,c11951,c12025,c12028,c12089,c12103]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f11899,t11899,c11899.box),(f11934,t11934,c11934.box),(f11950,t11950,c11950.box),(f11951,t11951,c11951.box),(f12025,t12025,c12025.box),(f12028,t12028,c12028.box),(f12089,t12089,c12089.box),(f12103,t12103,c12103.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check11899 : FifthStrict.CornerKernel.rawCheck f11899 t11899 c11899.box = true := check_of_batch batchCheckOK 0 rfl
theorem area11899 : StrictCut c11899 := physical c11899 f11899 t11899 check11899
theorem check11934 : FifthStrict.CornerKernel.rawCheck f11934 t11934 c11934.box = true := check_of_batch batchCheckOK 1 rfl
theorem area11934 : StrictCut c11934 := physical c11934 f11934 t11934 check11934
theorem check11950 : FifthStrict.CornerKernel.rawCheck f11950 t11950 c11950.box = true := check_of_batch batchCheckOK 2 rfl
theorem area11950 : StrictCut c11950 := physical c11950 f11950 t11950 check11950
theorem check11951 : FifthStrict.CornerKernel.rawCheck f11951 t11951 c11951.box = true := check_of_batch batchCheckOK 3 rfl
theorem area11951 : StrictCut c11951 := physical c11951 f11951 t11951 check11951
theorem check12025 : FifthStrict.CornerKernel.rawCheck f12025 t12025 c12025.box = true := check_of_batch batchCheckOK 4 rfl
theorem area12025 : StrictCut c12025 := physical c12025 f12025 t12025 check12025
theorem check12028 : FifthStrict.CornerKernel.rawCheck f12028 t12028 c12028.box = true := check_of_batch batchCheckOK 5 rfl
theorem area12028 : StrictCut c12028 := physical c12028 f12028 t12028 check12028
theorem check12089 : FifthStrict.CornerKernel.rawCheck f12089 t12089 c12089.box = true := check_of_batch batchCheckOK 6 rfl
theorem area12089 : StrictCut c12089 := physical c12089 f12089 t12089 check12089
theorem check12103 : FifthStrict.CornerKernel.rawCheck f12103 t12103 c12103.box = true := check_of_batch batchCheckOK 7 rfl
theorem area12103 : StrictCut c12103 := physical c12103 f12103 t12103 check12103
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area11899
  · exact area11934
  · exact area11950
  · exact area11951
  · exact area12025
  · exact area12028
  · exact area12089
  · exact area12103
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0836
