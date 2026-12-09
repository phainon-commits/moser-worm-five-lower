import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner1019
def c18770 : Cut := ⟨18770,[(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-8610882487532389,-8072702332061615),(-10878787173485114,-8159090380113836),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f18770 : AnnotatedLeaf := [⟨⟨415993894284516,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨27552761788324703,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨21396909350051671,[0, 6, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨22691929005267044,[0, 9, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t18770 : CornerProof.Search := (.branch (1,0) .done (.branch (2,0) (.branch (2,3) (.branch (0,3) .done (.branch (1,1) .done (.branch (0,1) (.branch (0,0) (.branch (2,1) .done .done) .done) .done))) .done) .done))
def c18961 : Cut := ⟨18961,[(56593902016227524,61310060517579817),(90196531338362613,91080811057366168),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def f18961 : AnnotatedLeaf := [⟨⟨21211780225825434,[0, 2, 1, 11, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨15215778690685626,[0, 2, 10, 1, 4, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2149308983035777,[0, 9, 2, 10, 1, 3, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨33480726138381097,[0, 9, 2, 1, 3, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩]
def t18961 : CornerProof.Search := (.branch (2,0) .done (.branch (2,1) (.branch (1,1) (.branch (0,0) (.branch (0,3) (.branch (1,0) .done (.branch (0,1) .done (.branch (1,3) .done .done))) .done) .done) .done) .done))
def c19878 : Cut := ⟨19878,[(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(0,7074237752028440),(1359848396685639,2039772595028458),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-9687242798473938),(0,5439393586742556),(-4305441243766195,0)]⟩
def f19878 : AnnotatedLeaf := [⟨⟨6551459955290833,[0, 6, 2, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨27243157166964628,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10438461457329088,[0, 6, 2, 7, 1, 3, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨27824515458343385,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t19878 : CornerProof.Search := (.branch (2,3) .done (.branch (1,3) .done (.branch (0,3) (.branch (2,1) (.branch (1,0) .done (.branch (1,1) .done .done)) (.branch (1,1) .done (.branch (1,0) .done .done))) .done)))
def c20637 : Cut := ⟨20637,[(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(3537118876014220,14148475504056880),(-18357953355256130,-17678029156913310),(-9149062643003164,-8610882487532389),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-4079545190056918,0),(-4305441243766195,-2152720621883098)]⟩
def f20637 : AnnotatedLeaf := [⟨⟨50915206644255312,[4, 0, 9, 6, 2, 7, 10, 1, 11, 3]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨729649504678129,[4, 0, 9, 6, 2, 7, 10, 1, 3]⟩,(.rotate 8 .terminal)⟩,⟨⟨9983813192617192,[4, 0, 9, 2, 7, 1, 8, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10428924696377301,[4, 0, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t20637 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (2,3) (.branch (0,3) (.branch (2,2) (.branch (2,1) .done (.branch (1,0) (.branch (1,3) .done .done) .done)) .done) .done) .done)) .done)
def c20988 : Cut := ⟨20988,[(0,9432317002704587),(81353734148327062,83122293586334172),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,12817514034898134),(-10878787173485114,-5439393586742557),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f20988 : AnnotatedLeaf := [⟨⟨19531133310478048,[4, 12, 0, 2, 5, 1, 11, 6]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨2536641246595120,[4, 12, 0, 2, 5, 10, 1, 6]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨10317952604534020,[0, 2, 5, 10, 1, 7, 8, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨39671866876320746,[0, 5, 10, 1, 11, 6, 7, 8, 12]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t20988 : CornerProof.Search := (.branch (0,3) (.branch (1,1) (.branch (1,0) (.branch (2,1) (.branch (2,3) .done (.branch (0,0) .done (.branch (0,1) .done (.branch (1,3) .done .done)))) .done) .done) .done) .done)
def c21266 : Cut := ⟨21266,[(16506554754733027,18864634005409174),(113187804032455044,134410517288540364),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-19037877553598949,-10878787173485114),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f21266 : AnnotatedLeaf := [⟨⟨23179293159307884,[9, 2, 1, 11, 6, 4, 0]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨25597848801230893,[2, 5, 10, 1, 4, 7, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2968481401394747,[9, 2, 5, 10, 1, 6, 4, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20311970675994410,[2, 1, 6, 4, 7, 12, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩]
def t21266 : CornerProof.Search := (.branch (1,1) (.branch (1,0) (.branch (0,1) .done (.branch (0,3) (.branch (1,3) .done .done) .done)) (.branch (0,1) .done (.branch (2,1) (.branch (2,3) .done .done) .done))) .done)
def c21304 : Cut := ⟨21304,[(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(0,1359848396685639),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f21304 : AnnotatedLeaf := [⟨⟨9609884863991361,[0, 9, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨21183448909231978,[7, 0, 9, 2, 10, 1, 11, 6, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal (.cut 1 4 true (.side 7 true) .terminal .terminal))⟩,⟨⟨12283829985064949,[0, 9, 2, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨28980430279639646,[0, 8, 1, 11, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩]
def t21304 : CornerProof.Search := (.branch (1,1) (.branch (1,3) (.branch (2,0) (.branch (1,0) .done (.branch (2,1) (.branch (0,3) (.branch (0,1) .done (.branch (0,0) .done .done)) .done) .done)) .done) .done) .done)
def c25968 : Cut := ⟨25968,[(9432317002704587,14148475504056880),(431528502873734856,452751216129820178),(3537118876014220,7074237752028440),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]⟩
def f25968 : AnnotatedLeaf := [⟨⟨48887371560615139,[8, 12, 9, 2, 6, 10, 1, 11, 7]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨4212692816003433,[0, 5, 6, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14446957092621410,[9, 2, 6, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4510572568687952,[4, 12, 0, 2, 6, 1, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩]
def t25968 : CornerProof.Search := (.branch (1,0) (.branch (0,0) (.branch (0,1) .done (.branch (2,0) .done (.branch (2,3) .done .done))) (.branch (1,3) (.branch (2,0) .done .done) (.branch (0,1) .done .done))) .done)
def cuts : List Cut := [c18770,c18961,c19878,c20637,c20988,c21266,c21304,c25968]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f18770,t18770,c18770.box),(f18961,t18961,c18961.box),(f19878,t19878,c19878.box),(f20637,t20637,c20637.box),(f20988,t20988,c20988.box),(f21266,t21266,c21266.box),(f21304,t21304,c21304.box),(f25968,t25968,c25968.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check18770 : FifthStrict.CornerKernel.rawCheck f18770 t18770 c18770.box = true := check_of_batch batchCheckOK 0 rfl
theorem area18770 : StrictCut c18770 := physical c18770 f18770 t18770 check18770
theorem check18961 : FifthStrict.CornerKernel.rawCheck f18961 t18961 c18961.box = true := check_of_batch batchCheckOK 1 rfl
theorem area18961 : StrictCut c18961 := physical c18961 f18961 t18961 check18961
theorem check19878 : FifthStrict.CornerKernel.rawCheck f19878 t19878 c19878.box = true := check_of_batch batchCheckOK 2 rfl
theorem area19878 : StrictCut c19878 := physical c19878 f19878 t19878 check19878
theorem check20637 : FifthStrict.CornerKernel.rawCheck f20637 t20637 c20637.box = true := check_of_batch batchCheckOK 3 rfl
theorem area20637 : StrictCut c20637 := physical c20637 f20637 t20637 check20637
theorem check20988 : FifthStrict.CornerKernel.rawCheck f20988 t20988 c20988.box = true := check_of_batch batchCheckOK 4 rfl
theorem area20988 : StrictCut c20988 := physical c20988 f20988 t20988 check20988
theorem check21266 : FifthStrict.CornerKernel.rawCheck f21266 t21266 c21266.box = true := check_of_batch batchCheckOK 5 rfl
theorem area21266 : StrictCut c21266 := physical c21266 f21266 t21266 check21266
theorem check21304 : FifthStrict.CornerKernel.rawCheck f21304 t21304 c21304.box = true := check_of_batch batchCheckOK 6 rfl
theorem area21304 : StrictCut c21304 := physical c21304 f21304 t21304 check21304
theorem check25968 : FifthStrict.CornerKernel.rawCheck f25968 t25968 c25968.box = true := check_of_batch batchCheckOK 7 rfl
theorem area25968 : StrictCut c25968 := physical c25968 f25968 t25968 check25968
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area18770
  · exact area18961
  · exact area19878
  · exact area20637
  · exact area20988
  · exact area21266
  · exact area21304
  · exact area25968
#print axioms covers
end FifthStrict.CloudFourWeightedCorner1019
