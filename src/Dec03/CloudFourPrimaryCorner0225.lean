import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0225
def c25979 : Cut := ⟨25979,[(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-2152720621883098,0)]⟩
def f25979 : AnnotatedLeaf := [⟨⟨66725934830863872,[11, 4, 0, 2, 10, 1]⟩,.terminal⟩,⟨⟨5331659207064064,[0, 2, 7, 10, 1, 11, 5]⟩,.terminal⟩]
def t25979 : CornerProof.Search := (.branch (0,3) .done (.branch (2,0) (.branch (2,3) (.branch (2,1) (.branch (0,0) .done (.branch (1,0) (.branch (1,3) .done .done) .done)) .done) .done) .done))
def c26864 : Cut := ⟨26864,[(61310060517579817,66026219018932111),(309497901651244261,311266461089251372),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(-6458161865649292,-4586826148484302),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f26864 : AnnotatedLeaf := [⟨⟨57900252572762624,[1, 11, 4, 0, 9, 7]⟩,.terminal⟩,⟨⟨14157341465165312,[0, 7, 1, 11, 4]⟩,.terminal⟩]
def t26864 : CornerProof.Search := (.branch (0,1) (.branch (2,3) (.branch (0,3) .done (.branch (2,0) .done (.branch (1,1) .done (.branch (1,0) (.branch (0,0) .done .done) .done)))) .done) .done)
def c32701 : Cut := ⟨32701,[(56593902016227524,66026219018932111),(211342852841849652,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(5439393586742556,5779355685913965),(-2152720621883098,-1076360310941549)]⟩
def f32701 : AnnotatedLeaf := [⟨⟨67382041462034176,[0, 8, 10, 11, 6]⟩,.terminal⟩,⟨⟨4675552575893760,[4, 0, 7, 2, 10, 3]⟩,.terminal⟩]
def t32701 : CornerProof.Search := (.branch (1,0) .done (.branch (2,3) (.branch (2,0) (.branch (1,3) .done (.branch (0,1) (.branch (2,1) (.branch (0,0) .done .done) .done) .done)) .done) .done))
def c32957 : Cut := ⟨32957,[(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(5305678314021330,7074237752028440),(-1359848396685640,-679924198342820),(-3229080932824647,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f32957 : AnnotatedLeaf := [⟨⟨52890958988770816,[1, 3, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨19166635049157120,[2, 1, 11, 3, 8, 5, 12, 0]⟩,.terminal⟩]
def t32957 : CornerProof.Search := (.branch (1,1) (.branch (2,0) .done (.branch (0,3) (.branch (0,1) (.branch (2,3) (.branch (0,0) (.branch (1,0) .done .done) .done) .done) .done) .done)) .done)
def c717 : Cut := ⟨717,[(61310060517579817,63668139768255964),(208247873825337209,208468943755088098),(5084608384270441,5305678314021330),(16318180760227669,16998104958570488),(-6951454463490079,-6458161865649292),(7479166181771014,8159090380113834),(-8610882487532389,-7663400065831435),(3399620991714097,3569602041299802),(-2152720621883098,-1614540466412324)]⟩
def f717 : AnnotatedLeaf := [⟨⟨61308657853713408,[10, 1, 6, 12, 0, 8]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨5054372056800512,[0, 8, 10, 1, 3, 6]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨5694564127414016,[0, 2, 10, 1, 3, 6]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t717 : CornerProof.Search := (.branch (2,1) (.branch (2,3) .done (.branch (2,0) (.branch (0,3) (.branch (1,0) .done (.branch (1,3) .done (.branch (0,0) .done .done))) .done) .done)) .done)
def c2327 : Cut := ⟨2327,[(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(6189958033024885,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-8341792409797002),(10878787173485113,12238635570170752),(-10225422953944712,-9687242798473938),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]⟩
def f2327 : AnnotatedLeaf := [⟨⟨9244282089532672,[6, 2, 7, 1, 3, 5, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨29659923207092224,[5, 0, 9, 6, 2, 7, 10, 1, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨33153388741303040,[6, 2, 7, 1, 3, 8, 4, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩]
def t2327 : CornerProof.Search := (.branch (0,1) (.branch (0,3) (.branch (2,3) .done (.branch (0,0) (.branch (1,1) .done (.branch (2,0) .done (.branch (2,1) .done .done))) .done)) .done) .done)
def c4263 : Cut := ⟨4263,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-8610882487532389,-6458161865649292),(-8159090380113836,-6799241983428197),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-1076360310941549,0)]⟩
def f4263 : AnnotatedLeaf := [⟨⟨50450423827970816,[6, 2, 7, 10, 1, 11, 8, 5, 12, 0]⟩,.terminal⟩,⟨⟨14216323435782912,[6, 2, 7, 1, 3, 4, 0]⟩,.terminal⟩,⟨⟨7390846774174208,[6, 2, 7, 10, 1, 11, 5, 12, 0]⟩,.terminal⟩]
def t4263 : CornerProof.Search := (.branch (2,0) (.branch (2,1) (.branch (2,3) .done (.branch (1,1) (.branch (0,1) .done (.branch (0,3) (.branch (1,0) .done .done) .done)) .done)) .done) .done)
def c4886 : Cut := ⟨4886,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14278408165199213,-13938446066027803),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f4886 : AnnotatedLeaf := [⟨⟨33810292251661312,[6, 2, 7, 1, 8, 4, 0]⟩,.terminal⟩,⟨⟨30154639907276544,[6, 2, 7, 1, 5, 4, 0]⟩,.terminal⟩,⟨⟨8092661878990080,[0, 6, 2, 7, 10, 1, 8, 5, 4]⟩,.terminal⟩]
def t4886 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) .done (.branch (2,3) .done (.branch (2,0) (.branch (1,0) (.branch (1,3) .done (.branch (0,0) .done .done)) .done) .done))))
def cuts : List Cut := [c25979,c26864,c32701,c32957,c717,c2327,c4263,c4886]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f25979,t25979,c25979.box),(f26864,t26864,c26864.box),(f32701,t32701,c32701.box),(f32957,t32957,c32957.box),(f717,t717,c717.box),(f2327,t2327,c2327.box),(f4263,t4263,c4263.box),(f4886,t4886,c4886.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check25979 : FifthStrict.CornerKernel.rawCheck f25979 t25979 c25979.box = true := check_of_batch batchCheckOK 0 rfl
theorem area25979 : StrictCut c25979 := physical c25979 f25979 t25979 check25979
theorem check26864 : FifthStrict.CornerKernel.rawCheck f26864 t26864 c26864.box = true := check_of_batch batchCheckOK 1 rfl
theorem area26864 : StrictCut c26864 := physical c26864 f26864 t26864 check26864
theorem check32701 : FifthStrict.CornerKernel.rawCheck f32701 t32701 c32701.box = true := check_of_batch batchCheckOK 2 rfl
theorem area32701 : StrictCut c32701 := physical c32701 f32701 t32701 check32701
theorem check32957 : FifthStrict.CornerKernel.rawCheck f32957 t32957 c32957.box = true := check_of_batch batchCheckOK 3 rfl
theorem area32957 : StrictCut c32957 := physical c32957 f32957 t32957 check32957
theorem check717 : FifthStrict.CornerKernel.rawCheck f717 t717 c717.box = true := check_of_batch batchCheckOK 4 rfl
theorem area717 : StrictCut c717 := physical c717 f717 t717 check717
theorem check2327 : FifthStrict.CornerKernel.rawCheck f2327 t2327 c2327.box = true := check_of_batch batchCheckOK 5 rfl
theorem area2327 : StrictCut c2327 := physical c2327 f2327 t2327 check2327
theorem check4263 : FifthStrict.CornerKernel.rawCheck f4263 t4263 c4263.box = true := check_of_batch batchCheckOK 6 rfl
theorem area4263 : StrictCut c4263 := physical c4263 f4263 t4263 check4263
theorem check4886 : FifthStrict.CornerKernel.rawCheck f4886 t4886 c4886.box = true := check_of_batch batchCheckOK 7 rfl
theorem area4886 : StrictCut c4886 := physical c4886 f4886 t4886 check4886
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area25979
  · exact area26864
  · exact area32701
  · exact area32957
  · exact area717
  · exact area2327
  · exact area4263
  · exact area4886
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0225
