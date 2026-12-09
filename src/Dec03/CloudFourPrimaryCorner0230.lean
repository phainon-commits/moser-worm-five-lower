import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0230
def c974 : Cut := ⟨974,[(58951981266903670,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-8839014578456656,-8159090380113836),(-3229080932824647,-2152720621883098),(-3059658892542689,-2889677842956984),(0,538180155470774)]⟩
def f974 : AnnotatedLeaf := [⟨⟨8905093828844544,[12, 0, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨20310599036072448,[1, 5, 12, 0, 6, 2]⟩,.terminal⟩,⟨⟨14681488153773056,[12, 0, 9, 2, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18952573211864832,[12, 0, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨4200527733489664,[12, 0, 9, 2, 7, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5007312073883392,[12, 0, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t974 : CornerProof.Search := (.branch (0,0) (.branch (2,1) (.branch (0,1) (.branch (2,0) .done (.branch (1,3) (.branch (0,3) .done (.branch (2,3) .done .done)) .done)) .done) .done) .done)
def c1144 : Cut := ⟨1144,[(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(5305678314021330,7074237752028440),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-4305441243766195,-4036351166030808),(0,339962099171409),(-1076360310941549,0)]⟩
def f1144 : AnnotatedLeaf := [⟨⟨11339936343759616,[0, 2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨17151734020666112,[2, 1, 11, 8, 5, 0]⟩,.terminal⟩,⟨⟨6503916358084096,[0, 2, 10, 1, 11, 3, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨23632921957860352,[0, 2, 10, 1, 11, 3, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2597759569568512,[4, 0, 6, 2, 10, 1, 11]⟩,.terminal⟩,⟨⟨10831325787989248,[2, 1, 11, 3, 4, 0]⟩,.terminal⟩]
def t1144 : CornerProof.Search := (.branch (1,1) (.branch (2,0) (.branch (2,3) (.branch (0,3) (.branch (2,1) .done (.branch (1,0) .done (.branch (1,3) .done .done))) .done) .done) .done) .done)
def c1471 : Cut := ⟨1471,[(70742377520284405,71921417145622478),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-8437804470108928,-6458161865649292),(-10198862975142295,-9518938776799475),(-8610882487532389,-7534522176590841),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]⟩
def f1471 : AnnotatedLeaf := [⟨⟨12423609645402368,[6, 2, 7, 1, 11, 3, 5, 4, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨8194799184345344,[6, 2, 10, 1, 3, 8, 5, 12, 0, 9]⟩,(.cut 1 6 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨5737399953987840,[6, 2, 7, 1, 3, 8, 5, 12, 0, 9]⟩,(.cut 1 6 true (.side 7 true) (.cut 0 3 true (.side 7 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨23931813488012544,[6, 2, 7, 10, 1, 11, 8, 5, 4, 12, 0]⟩,(.cut 0 6 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨16074878955852800,[8, 5, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨5695092810327040,[0, 6, 2, 7, 1, 3, 4]⟩,.terminal⟩]
def t1471 : CornerProof.Search := (.branch (1,1) (.branch (0,3) (.branch (0,0) (.branch (0,1) (.branch (1,3) .done .done) .done) (.branch (0,1) (.branch (1,3) .done .done) .done)) .done) .done)
def c2320 : Cut := ⟨2320,[(68384298269608258,70742377520284405),(341774111394874020,342216251254375798),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-8745427526400083,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f2320 : AnnotatedLeaf := [⟨⟨4592876243365376,[7, 1, 4, 12, 0, 6, 2]⟩,.terminal⟩,⟨⟨16414488212720128,[5, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨21155874806599168,[7, 1, 5, 12, 0, 9, 6, 2]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨11791283003736576,[10, 11, 8, 5, 12, 0, 9, 6, 2, 7]⟩,(.cut 3 8 true (.side 12 true) (.cut 0 4 true (.side 12 true) .terminal .terminal) (.cut 2 5 true (.side 11 true) .terminal .terminal))⟩,⟨⟨9880096741487104,[7, 11, 5, 12, 0, 6, 2]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩,⟨⟨8222975030019584,[2, 7, 10, 1, 3, 5, 12, 0, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t2320 : CornerProof.Search := (.branch (1,0) (.branch (2,3) .done (.branch (0,1) .done (.branch (1,3) .done (.branch (0,0) .done (.branch (2,1) .done (.branch (1,1) .done .done)))))) .done)
def c14839 : Cut := ⟨14839,[(61310060517579817,63668139768255964),(313035020527258482,314803579965265592),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(8159090380113834,8839014578456653),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-1614540466412324,-1076360310941549)]⟩
def f14839 : AnnotatedLeaf := [⟨⟨21706632377776128,[12, 0, 9, 6, 2, 7, 10, 3, 11, 5]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨20756302886206208,[12, 0, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13689944586943744,[12, 0, 9, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7418190715984640,[12, 0, 9, 2, 10, 3, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2954541532135680,[0, 2, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2879920220870400,[5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨2652061718011136,[0, 7, 3, 5, 12]⟩,.terminal⟩]
def t14839 : CornerProof.Search := (.branch (2,0) (.branch (2,3) (.branch (1,3) .done (.branch (0,1) (.branch (0,3) (.branch (1,0) (.branch (1,1) .done .done) .done) .done) .done)) .done) .done)
def c26644 : Cut := ⟨26644,[(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4759469388399738),(-3767261088295421,-3229080932824647),(-8839014578456656,-8159090380113836),(-5381801554707744,-4305441243766195),(-2719696793371279,-679924198342820),(-1076360310941549,0)]⟩
def f26644 : AnnotatedLeaf := [⟨⟨7192781407109888,[6, 2, 10, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨18489905530674176,[1, 5, 12, 0, 9, 6, 2]⟩,.terminal⟩,⟨⟨11386943280213248,[1, 4, 0, 9, 6, 2]⟩,.terminal⟩,⟨⟨15623108336051200,[2, 1, 3, 4, 0, 6]⟩,.terminal⟩,⟨⟨6087626154624512,[6, 2, 10, 1, 11, 4, 0]⟩,.terminal⟩,⟨⟨9558034226956544,[6, 2, 10, 1, 11, 8, 4, 12, 0]⟩,.terminal⟩,⟨⟨3719195102298368,[6, 2, 10, 1, 4, 12, 0]⟩,.terminal⟩]
def t26644 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (1,1) .done (.branch (0,3) .done (.branch (0,2) (.branch (2,0) (.branch (1,3) .done .done) .done) .done))) .done))
def c706 : Cut := ⟨706,[(58951981266903670,61310060517579817),(208690013684838987,210458573122846097),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-6323616826781599),(0,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
def f706 : AnnotatedLeaf := [⟨⟨9540016214771200,[0, 7, 8, 1, 3, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨17254793789051136,[0, 2, 10, 1, 3, 6]⟩,.terminal⟩,⟨⟨6758788838590976,[0, 2, 8, 1, 3, 6]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1921932800735232,[6, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨4737971261290496,[6, 0, 7, 2, 8, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12596797870096896,[1, 4, 12, 0, 9, 2]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨11166586269461504,[2, 1, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8080706993930496,[4, 0, 7, 2, 8, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩]
def t706 : CornerProof.Search := (.branch (0,3) (.branch (1,1) (.branch (2,3) .done (.branch (0,1) (.branch (1,3) .done (.branch (1,0) (.branch (2,1) .done .done) .done)) .done)) .done) .done)
def c719 : Cut := ⟨719,[(61310060517579817,63668139768255964),(208468943755088098,208690013684838987),(5305678314021330,7074237752028440),(12918559768513571,13598483966856391),(-6996342021120067,-6458161865649292),(5439393586742556,6119317785085375),(-8341792409797002,-8072702332061615),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f719 : AnnotatedLeaf := [⟨⟨26628244743805184,[12, 0, 9, 8, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5720248544644864,[0, 2, 8, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2171769706608128,[0, 2, 1, 6, 12]⟩,.terminal⟩,⟨⟨16989755373315840,[12, 0, 9, 2, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨4524759807426816,[2, 1, 11, 6, 12, 0]⟩,.terminal⟩,⟨⟨3151258660314368,[12, 0, 7, 8, 10, 1, 3, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7066929955717888,[1, 6, 12, 0, 9, 7, 8]⟩,.terminal⟩,⟨⟨5804627246094848,[6, 12, 0, 7, 8, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩]
def t719 : CornerProof.Search := (.branch (1,3) .done (.branch (1,1) (.branch (2,1) .done (.branch (0,3) (.branch (2,3) .done (.branch (0,0) (.branch (2,0) .done .done) .done)) .done)) .done))
def cuts : List Cut := [c974,c1144,c1471,c2320,c14839,c26644,c706,c719]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f974,t974,c974.box),(f1144,t1144,c1144.box),(f1471,t1471,c1471.box),(f2320,t2320,c2320.box),(f14839,t14839,c14839.box),(f26644,t26644,c26644.box),(f706,t706,c706.box),(f719,t719,c719.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check974 : FifthStrict.CornerKernel.rawCheck f974 t974 c974.box = true := check_of_batch batchCheckOK 0 rfl
theorem area974 : StrictCut c974 := physical c974 f974 t974 check974
theorem check1144 : FifthStrict.CornerKernel.rawCheck f1144 t1144 c1144.box = true := check_of_batch batchCheckOK 1 rfl
theorem area1144 : StrictCut c1144 := physical c1144 f1144 t1144 check1144
theorem check1471 : FifthStrict.CornerKernel.rawCheck f1471 t1471 c1471.box = true := check_of_batch batchCheckOK 2 rfl
theorem area1471 : StrictCut c1471 := physical c1471 f1471 t1471 check1471
theorem check2320 : FifthStrict.CornerKernel.rawCheck f2320 t2320 c2320.box = true := check_of_batch batchCheckOK 3 rfl
theorem area2320 : StrictCut c2320 := physical c2320 f2320 t2320 check2320
theorem check14839 : FifthStrict.CornerKernel.rawCheck f14839 t14839 c14839.box = true := check_of_batch batchCheckOK 4 rfl
theorem area14839 : StrictCut c14839 := physical c14839 f14839 t14839 check14839
theorem check26644 : FifthStrict.CornerKernel.rawCheck f26644 t26644 c26644.box = true := check_of_batch batchCheckOK 5 rfl
theorem area26644 : StrictCut c26644 := physical c26644 f26644 t26644 check26644
theorem check706 : FifthStrict.CornerKernel.rawCheck f706 t706 c706.box = true := check_of_batch batchCheckOK 6 rfl
theorem area706 : StrictCut c706 := physical c706 f706 t706 check706
theorem check719 : FifthStrict.CornerKernel.rawCheck f719 t719 c719.box = true := check_of_batch batchCheckOK 7 rfl
theorem area719 : StrictCut c719 := physical c719 f719 t719 check719
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area974
  · exact area1144
  · exact area1471
  · exact area2320
  · exact area14839
  · exact area26644
  · exact area706
  · exact area719
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0230
