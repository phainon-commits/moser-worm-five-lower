import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner1033
def c21086 : Cut := ⟨21086,[(63668139768255964,66026219018932111),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]⟩
def f21086 : AnnotatedLeaf := [⟨⟨22664776118593637,[0, 9, 5, 10, 1, 3, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨29397941533757466,[0, 9, 2, 10, 1, 3, 7, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨13129714428634441,[0, 2, 10, 1, 3, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨6865161956942390,[0, 9, 5, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t21086 : CornerProof.Search := (.branch (0,1) (.branch (2,1) .done (.branch (1,3) .done (.branch (0,0) (.branch (0,3) (.branch (1,1) (.branch (2,0) (.branch (1,0) .done .done) .done) (.branch (1,0) .done .done)) .done) .done))) .done)
def c21160 : Cut := ⟨21160,[(63668139768255964,66026219018932111),(84890853024341283,106113566280426603),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]⟩
def f21160 : AnnotatedLeaf := [⟨⟨14536010551077094,[0, 9, 8, 5, 10, 3, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20392199240908269,[0, 9, 2, 10, 3, 7]⟩,(.rotate 5 .terminal)⟩,⟨⟨17153155408959157,[0, 8, 5, 3, 11, 4]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨19976228836983414,[0, 2, 10, 3, 11, 7]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩]
def t21160 : CornerProof.Search := (.branch (2,3) (.branch (1,0) .done (.branch (2,1) .done (.branch (2,0) (.branch (0,3) .done (.branch (0,0) (.branch (1,2) (.branch (1,1) .done (.branch (0,1) .done .done)) .done) .done)) .done))) .done)
def c27933 : Cut := ⟨27933,[(61310060517579817,66026219018932111),(212227132560853208,215764251436867428),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f27933 : AnnotatedLeaf := [⟨⟨12452066957148160,[0, 9, 7, 8, 1, 11, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨35069099033633735,[8, 10, 1, 11, 6, 0, 9, 7]⟩,(.rotate 4 .terminal)⟩,⟨⟨21090961257902040,[0, 9, 7, 8, 1, 3, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3445466789243999,[0, 7, 8, 1, 11, 6, 12]⟩,(.rotate 1 .terminal)⟩]
def t27933 : CornerProof.Search := (.branch (2,3) (.branch (1,1) .done (.branch (1,0) .done (.branch (0,1) (.branch (0,0) (.branch (2,0) .done (.branch (0,3) .done (.branch (1,3) .done (.branch (1,2) .done .done)))) .done) .done))) .done)
def c31383 : Cut := ⟨31383,[(63668139768255964,66026219018932111),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(17678029156913308,18017991256084717),(-8072702332061615,-7534522176590841),(10198862975142293,10878787173485113),(-11839963420357035,-10777538327526480),(2719696793371278,4079545190056917),(-2152720621883098,-1614540466412324)]⟩
def f31383 : AnnotatedLeaf := [⟨⟨44604818159163219,[0, 6, 7, 3, 11, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨17975003127586977,[0, 9, 2, 3, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨7109489672634077,[0, 2, 10, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2368283078543662,[0, 9, 7, 10, 3, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t31383 : CornerProof.Search := (.branch (2,1) (.branch (0,1) .done (.branch (0,0) (.branch (2,0) .done (.branch (0,3) .done (.branch (1,0) .done (.branch (1,3) .done (.branch (1,1) .done (.branch (1,2) .done .done)))))) .done)) .done)
def c6946 : Cut := ⟨6946,[(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]⟩
def f6946 : AnnotatedLeaf := [⟨⟨14813773279471877,[0, 2, 10, 1, 3, 5, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨19702942144674200,[0, 2, 10, 1, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨22376551407975588,[0, 9, 6, 7, 1, 5, 4, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9990338810381200,[0, 6, 7, 1, 3, 5, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨5173988395425069,[0, 9, 7, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def t6946 : CornerProof.Search := (.branch (2,3) .done (.branch (0,3) (.branch (0,1) (.branch (2,0) (.branch (0,0) .done .done) .done) (.branch (0,0) .done (.branch (1,1) (.branch (1,3) .done .done) .done))) (.branch (0,1) .done .done)))
def c8780 : Cut := ⟨8780,[(61310060517579817,63668139768255964),(311266461089251372,313035020527258482),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-6458161865649292,-6189071787913905),(6799241983428195,8159090380113834),(-11839963420357035,-10763603109415486),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f8780 : AnnotatedLeaf := [⟨⟨871522043383220,[0, 6, 7, 10, 1, 3, 4, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨8027698249274369,[0, 9, 7, 10, 1, 3, 5, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨38010552818473401,[0, 2, 10, 1, 3, 4, 12]⟩,.terminal⟩,⟨⟨14860283472387947,[0, 9, 7, 1, 3, 4, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨10287537454408996,[0, 9, 6, 7, 1, 3, 5, 12]⟩,(.rotate 7 .terminal)⟩]
def t8780 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (2,3) .done (.branch (0,0) (.branch (1,3) .done (.branch (2,0) (.branch (0,3) .done (.branch (1,0) .done .done)) (.branch (1,0) .done .done))) .done)) .done))
def c9979 : Cut := ⟨9979,[(0,2358079250676146),(118493482346476374,120262041784483484),(0,14148475504056880),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-16318180760227671,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,0),(2152720621883097,8610882487532388)]⟩
def f9979 : AnnotatedLeaf := [⟨⟨8463654924260907,[0, 5, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨2866383359556761,[2, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨42420829150969690,[0, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨13044669272079095,[9, 5, 10, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨5262057331061481,[0, 8, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t9979 : CornerProof.Search := (.branch (1,0) (.branch (2,3) (.branch (1,3) .done (.branch (0,1) (.branch (2,0) .done .done) .done)) .done) (.branch (2,1) (.branch (1,3) .done (.branch (0,1) (.branch (2,0) .done .done) .done)) .done))
def c10001 : Cut := ⟨10001,[(0,2358079250676146),(122030601222490594,123799160660497704),(0,14148475504056880),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,6458161865649291)]⟩
def f10001 : AnnotatedLeaf := [⟨⟨3357653946384866,[0, 2, 8, 5, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨14396134511258489,[0, 2, 5, 1, 6, 4, 7]⟩,.terminal⟩,⟨⟨28955317703714270,[0, 2, 8, 5, 10, 1, 6, 4, 7]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨9810241652732166,[0, 2, 8, 3, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨15538246223838142,[0, 2, 8, 5, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t10001 : CornerProof.Search := (.branch (2,0) (.branch (1,1) .done (.branch (0,0) .done (.branch (1,0) (.branch (1,3) .done .done) (.branch (0,3) (.branch (2,2) (.branch (2,3) .done (.branch (2,1) .done .done)) .done) .done)))) .done)
def cuts : List Cut := [c21086,c21160,c27933,c31383,c6946,c8780,c9979,c10001]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f21086,t21086,c21086.box),(f21160,t21160,c21160.box),(f27933,t27933,c27933.box),(f31383,t31383,c31383.box),(f6946,t6946,c6946.box),(f8780,t8780,c8780.box),(f9979,t9979,c9979.box),(f10001,t10001,c10001.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check21086 : FifthStrict.CornerKernel.rawCheck f21086 t21086 c21086.box = true := check_of_batch batchCheckOK 0 rfl
theorem area21086 : StrictCut c21086 := physical c21086 f21086 t21086 check21086
theorem check21160 : FifthStrict.CornerKernel.rawCheck f21160 t21160 c21160.box = true := check_of_batch batchCheckOK 1 rfl
theorem area21160 : StrictCut c21160 := physical c21160 f21160 t21160 check21160
theorem check27933 : FifthStrict.CornerKernel.rawCheck f27933 t27933 c27933.box = true := check_of_batch batchCheckOK 2 rfl
theorem area27933 : StrictCut c27933 := physical c27933 f27933 t27933 check27933
theorem check31383 : FifthStrict.CornerKernel.rawCheck f31383 t31383 c31383.box = true := check_of_batch batchCheckOK 3 rfl
theorem area31383 : StrictCut c31383 := physical c31383 f31383 t31383 check31383
theorem check6946 : FifthStrict.CornerKernel.rawCheck f6946 t6946 c6946.box = true := check_of_batch batchCheckOK 4 rfl
theorem area6946 : StrictCut c6946 := physical c6946 f6946 t6946 check6946
theorem check8780 : FifthStrict.CornerKernel.rawCheck f8780 t8780 c8780.box = true := check_of_batch batchCheckOK 5 rfl
theorem area8780 : StrictCut c8780 := physical c8780 f8780 t8780 check8780
theorem check9979 : FifthStrict.CornerKernel.rawCheck f9979 t9979 c9979.box = true := check_of_batch batchCheckOK 6 rfl
theorem area9979 : StrictCut c9979 := physical c9979 f9979 t9979 check9979
theorem check10001 : FifthStrict.CornerKernel.rawCheck f10001 t10001 c10001.box = true := check_of_batch batchCheckOK 7 rfl
theorem area10001 : StrictCut c10001 := physical c10001 f10001 t10001 check10001
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area21086
  · exact area21160
  · exact area27933
  · exact area31383
  · exact area6946
  · exact area8780
  · exact area9979
  · exact area10001
#print axioms covers
end FifthStrict.CloudFourWeightedCorner1033
