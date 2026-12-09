import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0110
def c29974 : Cut := ⟨29974,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,14148475504056880),(-17678029156913310,-16998104958570491),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-4305441243766195,-294301228449407)]⟩
def f29974 : AnnotatedLeaf := [⟨⟨3800092203994624,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨51355120426963200,[7, 1, 8, 5, 4, 0, 6, 2]⟩,.terminal⟩,⟨⟨16902381406970112,[7, 1, 3, 4, 0, 6, 2]⟩,.terminal⟩]
def t29974 : CornerProof.Search := (.branch (0,1) (.branch (1,0) (.branch (1,3) .done .done) .done) .done)
def c31774 : Cut := ⟨31774,[(70742377520284405,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-6727251943384680,-6458161865649292),(-8159090380113836,-6799241983428197),(-7803612254326228,-7534522176590841),(-2039772595028460,-1359848396685640),(-2152720621883098,0)]⟩
def f31774 : AnnotatedLeaf := [⟨⟨68707075764549376,[8, 5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨2237879092471040,[6, 2, 1, 3, 8, 5, 12, 0]⟩,.terminal⟩,⟨⟨1112639180907520,[6, 2, 1, 11, 3, 8, 5, 0]⟩,.terminal⟩]
def t31774 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (1,3) .done .done)) .done)
def c32501 : Cut := ⟨32501,[(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(3537118876014220,10611356628042660),(0,1359848396685639),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f32501 : AnnotatedLeaf := [⟨⟨46479491658496,[0, 2, 1, 4, 7]⟩,.terminal⟩,⟨⟨47109155835553792,[0, 2, 1, 11, 6, 4, 7]⟩,.terminal⟩,⟨⟨24901958710715648,[7, 0, 2, 10, 1, 6, 4]⟩,.terminal⟩]
def t32501 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (2,0) .done .done)) .done)
def c32898 : Cut := ⟨32898,[(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(0,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10574006609134771),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,6458161865649291)]⟩
def f32898 : AnnotatedLeaf := [⟨⟨59657304808109312,[2, 7, 1, 5]⟩,.terminal⟩,⟨⟨952671653875712,[2, 7, 1, 4, 5]⟩,.terminal⟩,⟨⟨11447617575942912,[2, 7, 1, 4]⟩,.terminal⟩]
def t32898 : CornerProof.Search := (.branch (0,0) .done (.branch (1,3) .done (.branch (1,1) .done .done)))
def c33780 : Cut := ⟨33780,[(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(7074237752028440,10611356628042660),(4079545190056917,4759469388399736),(-10225422953944712,-9687242798473938),(-1359848396685640,-679924198342820),(-12916323731298583,-11839963420357035),(0,1359848396685639),(-4305441243766195,-2152720621883098)]⟩
def f33780 : AnnotatedLeaf := [⟨⟨34964694512406528,[0, 6, 2, 1, 5]⟩,.terminal⟩,⟨⟨11566450955036416,[6, 2, 7, 1, 11, 4, 0]⟩,.terminal⟩,⟨⟨25526448570484992,[4, 0, 9, 6, 2, 7, 1]⟩,.terminal⟩]
def t33780 : CornerProof.Search := (.branch (2,3) (.branch (1,1) .done (.branch (0,3) .done .done)) .done)
def c490 : Cut := ⟨490,[(66026219018932111,70742377520284405),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-16658142859399081,-16318180760227671),(-15607224508652455,-15069044353181680),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]⟩
def f490 : AnnotatedLeaf := [⟨⟨34972026033825024,[5, 1, 6, 4, 7, 8]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨11083865068077312,[7, 8, 2, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨4887433182115840,[7, 8, 1, 6, 4]⟩,.terminal⟩,⟨⟨21114269753909760,[2, 1, 6, 4, 0, 7, 8]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t490 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (1,3) .done .done) .done))
def c547 : Cut := ⟨547,[(0,2358079250676146),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(7534522176590839,8610882487532388),(-13598483966856393,-12238635570170754),(9418152720738549,9687242798473936),(-5439393586742557,-2719696793371279),(633900022238876,2152720621883097)]⟩
def f547 : AnnotatedLeaf := [⟨⟨50515160905921792,[7, 0, 2, 8, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨3829943557422080,[5, 1, 6, 4, 7, 0, 2]⟩,.terminal⟩,⟨⟨5690765042566912,[4, 7, 0, 2, 8, 5, 1]⟩,.terminal⟩,⟨⟨12021724532017152,[0, 2, 3, 1, 6, 4, 7]⟩,.terminal⟩]
def t547 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (1,3) .done .done) .done))
def c573 : Cut := ⟨573,[(2358079250676146,3537118876014219),(122030601222490594,123799160660497704),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-13598483966856393,-12238635570170754),(10763603109415485,11839963420357033),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]⟩
def f573 : AnnotatedLeaf := [⟨⟨1706521693844480,[10, 1, 11, 6, 4, 7, 9, 0, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 3 7 true (.side 9 true) .terminal .terminal))⟩,⟨⟨50027975806954496,[6, 4, 7, 0, 2, 5, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨19942590271502848,[7, 0, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨380506265626112,[10, 1, 6, 4, 7, 0, 2]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩]
def t573 : CornerProof.Search := (.branch (0,1) .done (.branch (1,3) .done (.branch (0,3) .done .done)))
def cuts : List Cut := [c29974,c31774,c32501,c32898,c33780,c490,c547,c573]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f29974,t29974,c29974.box),(f31774,t31774,c31774.box),(f32501,t32501,c32501.box),(f32898,t32898,c32898.box),(f33780,t33780,c33780.box),(f490,t490,c490.box),(f547,t547,c547.box),(f573,t573,c573.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check29974 : FifthStrict.CornerKernel.rawCheck f29974 t29974 c29974.box = true := check_of_batch batchCheckOK 0 rfl
theorem area29974 : StrictCut c29974 := physical c29974 f29974 t29974 check29974
theorem check31774 : FifthStrict.CornerKernel.rawCheck f31774 t31774 c31774.box = true := check_of_batch batchCheckOK 1 rfl
theorem area31774 : StrictCut c31774 := physical c31774 f31774 t31774 check31774
theorem check32501 : FifthStrict.CornerKernel.rawCheck f32501 t32501 c32501.box = true := check_of_batch batchCheckOK 2 rfl
theorem area32501 : StrictCut c32501 := physical c32501 f32501 t32501 check32501
theorem check32898 : FifthStrict.CornerKernel.rawCheck f32898 t32898 c32898.box = true := check_of_batch batchCheckOK 3 rfl
theorem area32898 : StrictCut c32898 := physical c32898 f32898 t32898 check32898
theorem check33780 : FifthStrict.CornerKernel.rawCheck f33780 t33780 c33780.box = true := check_of_batch batchCheckOK 4 rfl
theorem area33780 : StrictCut c33780 := physical c33780 f33780 t33780 check33780
theorem check490 : FifthStrict.CornerKernel.rawCheck f490 t490 c490.box = true := check_of_batch batchCheckOK 5 rfl
theorem area490 : StrictCut c490 := physical c490 f490 t490 check490
theorem check547 : FifthStrict.CornerKernel.rawCheck f547 t547 c547.box = true := check_of_batch batchCheckOK 6 rfl
theorem area547 : StrictCut c547 := physical c547 f547 t547 check547
theorem check573 : FifthStrict.CornerKernel.rawCheck f573 t573 c573.box = true := check_of_batch batchCheckOK 7 rfl
theorem area573 : StrictCut c573 := physical c573 f573 t573 check573
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area29974
  · exact area31774
  · exact area32501
  · exact area32898
  · exact area33780
  · exact area490
  · exact area547
  · exact area573
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0110
