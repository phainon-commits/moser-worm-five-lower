import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0155
def c19601 : Cut := ⟨19601,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(10611356628042660,14148475504056880),(-16998104958570491,-16318180760227671),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-2483504610193907)]⟩
def f19601 : AnnotatedLeaf := [⟨⟨3033187202879232,[7, 1, 11, 4, 0, 9, 6, 2]⟩,.terminal⟩,⟨⟨51593704890490624,[7, 1, 8, 5, 4, 0, 6, 2]⟩,.terminal⟩,⟨⟨17430701944558080,[0, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩]
def t19601 : CornerProof.Search := (.branch (2,1) (.branch (2,3) (.branch (0,3) .done (.branch (1,0) .done .done)) .done) .done)
def c25508 : Cut := ⟨25508,[(71232063598742005,71355590902807024),(343100530973379353,344604553604916212),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-7534522176590841,-6996342021120067),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f25508 : AnnotatedLeaf := [⟨⟨34136733758809856,[6, 2, 7, 1, 3, 5, 4, 0]⟩,.terminal⟩,⟨⟨27631811269795840,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨10289049009322240,[6, 2, 1, 5, 4, 0]⟩,.terminal⟩]
def t25508 : CornerProof.Search := (.branch (1,3) .done (.branch (0,1) (.branch (0,0) .done (.branch (0,3) .done .done)) .done))
def c26694 : Cut := ⟨26694,[(0,9432317002704587),(313035020527258482,314803579965265592),(0,14148475504056880),(-16318180760227671,-10878787173485114),(9687242798473936,10225422953944710),(-8159090380113836,-7479166181771017),(10763603109415485,12916323731298582),(-5439393586742557,0),(2152720621883097,4305441243766194)]⟩
def f26694 : AnnotatedLeaf := [⟨⟨52347133663867904,[0, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨16033096454391296,[0, 7, 1, 4]⟩,.terminal⟩,⟨⟨3677363919668736,[0, 2, 7, 1, 4]⟩,.terminal⟩]
def t26694 : CornerProof.Search := (.branch (0,1) (.branch (1,0) (.branch (1,3) (.branch (0,0) .done .done) .done) .done) .done)
def c28268 : Cut := ⟨28268,[(63668139768255964,66026219018932111),(316572139403272702,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18017991256084717),(-7534522176590841,-6458161865649292),(9518938776799473,10198862975142293),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f28268 : AnnotatedLeaf := [⟨⟨40570634720194304,[3, 5, 12, 0, 9, 6, 7]⟩,.terminal⟩,⟨⟨18346957220705792,[0, 2, 7, 3, 5]⟩,.terminal⟩,⟨⟨13140002097027840,[5, 0, 6, 2, 10, 3]⟩,.terminal⟩]
def t28268 : CornerProof.Search := (.branch (2,0) .done (.branch (0,0) (.branch (2,3) .done (.branch (0,1) .done .done)) .done))
def c28909 : Cut := ⟨28909,[(70742377520284405,75458536021636699),(346637649849393573,367860363105478894),(10611356628042660,14148475504056880),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(0,10878787173485113),(-8610882487532389,-4907377958441727),(6799241983428195,8159090380113834),(0,2152720621883097)]⟩
def f28909 : AnnotatedLeaf := [⟨⟨68568055629447168,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨1502224814518272,[2, 10, 11, 8, 12, 0]⟩,.terminal⟩,⟨⟨1987313593962496,[10, 11, 12, 0, 6, 2]⟩,.terminal⟩]
def t28909 : CornerProof.Search := (.branch (0,3) .done (.branch (2,0) (.branch (2,1) (.branch (2,3) .done .done) .done) .done))
def c30623 : Cut := ⟨30623,[(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(-8159090380113836,0),(8610882487532388,12916323731298582),(-9518938776799475,-8159090380113836),(0,4305441243766194)]⟩
def f30623 : AnnotatedLeaf := [⟨⟨30812306039414784,[9, 3, 1, 4, 12]⟩,.terminal⟩,⟨⟨2777438831806720,[9, 10, 1, 4, 12]⟩,.terminal⟩,⟨⟨38467849166706432,[9, 2, 1, 4, 12]⟩,.terminal⟩]
def t30623 : CornerProof.Search := (.branch (2,0) .done (.branch (0,0) (.branch (0,3) (.branch (2,3) .done .done) .done) .done))
def c31656 : Cut := ⟨31656,[(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-1359848396685640,0),(-12171044285955281,-10763603109415486),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195)]⟩
def f31656 : AnnotatedLeaf := [⟨⟨49269506363193856,[9, 2, 10, 1, 4, 0]⟩,.terminal⟩,⟨⟨8067594986009344,[0, 9, 2, 1, 12]⟩,.terminal⟩,⟨⟨14720492688724736,[2, 1, 4, 12, 0, 9]⟩,.terminal⟩]
def t31656 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) .done (.branch (2,0) .done (.branch (2,3) .done .done))))
def c32311 : Cut := ⟨32311,[(0,1179039625338073),(122030601222490594,123799160660497704),(5305678314021330,10611356628042660),(-16318180760227671,-15638256561884852),(8610882487532388,9149062643003162),(-13598483966856393,-12238635570170754),(10763603109415485,11301783264886259),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]⟩
def f32311 : AnnotatedLeaf := [⟨⟨24702493529070848,[7, 0, 2, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨30547492023772928,[7, 0, 2, 3, 10, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨16807608485084160,[7, 9, 2, 3, 10, 1, 11, 6, 4]⟩,.terminal⟩]
def t32311 : CornerProof.Search := (.branch (0,1) .done (.branch (1,1) (.branch (2,0) (.branch (1,0) .done .done) .done) .done))
def cuts : List Cut := [c19601,c25508,c26694,c28268,c28909,c30623,c31656,c32311]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f19601,t19601,c19601.box),(f25508,t25508,c25508.box),(f26694,t26694,c26694.box),(f28268,t28268,c28268.box),(f28909,t28909,c28909.box),(f30623,t30623,c30623.box),(f31656,t31656,c31656.box),(f32311,t32311,c32311.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check19601 : FifthStrict.CornerKernel.rawCheck f19601 t19601 c19601.box = true := check_of_batch batchCheckOK 0 rfl
theorem area19601 : StrictCut c19601 := physical c19601 f19601 t19601 check19601
theorem check25508 : FifthStrict.CornerKernel.rawCheck f25508 t25508 c25508.box = true := check_of_batch batchCheckOK 1 rfl
theorem area25508 : StrictCut c25508 := physical c25508 f25508 t25508 check25508
theorem check26694 : FifthStrict.CornerKernel.rawCheck f26694 t26694 c26694.box = true := check_of_batch batchCheckOK 2 rfl
theorem area26694 : StrictCut c26694 := physical c26694 f26694 t26694 check26694
theorem check28268 : FifthStrict.CornerKernel.rawCheck f28268 t28268 c28268.box = true := check_of_batch batchCheckOK 3 rfl
theorem area28268 : StrictCut c28268 := physical c28268 f28268 t28268 check28268
theorem check28909 : FifthStrict.CornerKernel.rawCheck f28909 t28909 c28909.box = true := check_of_batch batchCheckOK 4 rfl
theorem area28909 : StrictCut c28909 := physical c28909 f28909 t28909 check28909
theorem check30623 : FifthStrict.CornerKernel.rawCheck f30623 t30623 c30623.box = true := check_of_batch batchCheckOK 5 rfl
theorem area30623 : StrictCut c30623 := physical c30623 f30623 t30623 check30623
theorem check31656 : FifthStrict.CornerKernel.rawCheck f31656 t31656 c31656.box = true := check_of_batch batchCheckOK 6 rfl
theorem area31656 : StrictCut c31656 := physical c31656 f31656 t31656 check31656
theorem check32311 : FifthStrict.CornerKernel.rawCheck f32311 t32311 c32311.box = true := check_of_batch batchCheckOK 7 rfl
theorem area32311 : StrictCut c32311 := physical c32311 f32311 t32311 check32311
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area19601
  · exact area25508
  · exact area26694
  · exact area28268
  · exact area28909
  · exact area30623
  · exact area31656
  · exact area32311
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0155
