import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner1034
def c11135 : Cut := ⟨11135,[(0,2358079250676146),(122030601222490594,123799160660497704),(0,14148475504056880),(-19037877553598949,-17678029156913310),(8072702332061613,8610882487532388),(-14958332363542032,-13598483966856393),(8610882487532388,10763603109415485),(-5439393586742557,0),(0,6458161865649291)]⟩
def f11135 : AnnotatedLeaf := [⟨⟨21819236646081103,[4, 7, 0, 2, 5, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨2261135453714749,[2, 5, 10, 1, 6, 4, 7, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨1220307894273980,[9, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨23371377255221354,[9, 8, 3, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩,⟨⟨23385536788636748,[2, 8, 5, 10, 1, 6, 4, 7, 0]⟩,(.cut 0 5 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t11135 : CornerProof.Search := (.branch (2,0) (.branch (2,1) (.branch (2,3) .done (.branch (1,3) (.branch (1,0) .done (.branch (2,2) (.branch (0,1) .done (.branch (0,3) .done (.branch (0,0) .done .done))) .done)) .done)) .done) .done)
def c12245 : Cut := ⟨12245,[(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,14148475504056880),(-13598483966856393,-12918559768513574),(-9149062643003164,-8610882487532389),(-16318180760227671,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,0),(-4305441243766195,-1115513525237997)]⟩
def f12245 : AnnotatedLeaf := [⟨⟨7831423322922152,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4445729745698801,[0, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨3765838747212543,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨35407921009909803,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨20606681212184634,[0, 9, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t12245 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (2,3) .done (.branch (1,0) (.branch (2,2) (.branch (1,3) (.branch (0,0) .done (.branch (2,0) (.branch (2,1) .done .done) .done)) .done) .done) .done))) .done)
def c12509 : Cut := ⟨12509,[(66026219018932111,75458536021636699),(82238013867330617,83122293586334172),(0,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,-8072702332061615),(0,5439393586742556),(-4305441243766195,0)]⟩
def f12509 : AnnotatedLeaf := [⟨⟨21675630018684730,[0, 9, 5, 1, 3, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3594696192999103,[0, 5, 10, 1, 3, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨25479624555211211,[0, 2, 1, 3, 7, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨16463997300156355,[5, 11, 7, 0]⟩,.terminal⟩,⟨⟨4843645970876535,[0, 2, 10, 1, 3, 7]⟩,(.cut 0 2 true (.side 2 true) .terminal .terminal)⟩]
def t12509 : CornerProof.Search := (.branch (0,3) (.branch (0,0) (.branch (0,1) (.branch (1,0) (.branch (1,1) (.branch (1,3) .done .done) .done) .done) (.branch (1,1) (.branch (1,0) .done (.branch (1,3) .done .done)) .done)) .done) .done)
def c12882 : Cut := ⟨12882,[(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,14148475504056880),(-13598483966856393,-12918559768513574),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-10225422953944712,-9687242798473938),(-5439393586742557,0),(-4305441243766195,-1076360310941549)]⟩
def f12882 : AnnotatedLeaf := [⟨⟨17438016444071249,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨15340561186569076,[0, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨12465545546285736,[0, 9, 6, 2, 7, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨11829608888208971,[0, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨14983861972792901,[2, 7, 10, 1, 8, 5, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t12882 : CornerProof.Search := (.branch (2,3) (.branch (0,1) (.branch (2,2) (.branch (1,3) (.branch (2,1) .done .done) .done) .done) .done) (.branch (0,1) (.branch (1,3) (.branch (2,2) (.branch (1,0) .done .done) .done) .done) .done))
def c16566 : Cut := ⟨16566,[(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-2152720621883098,0),(-13598483966856393,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(0,2152720621883097)]⟩
def f16566 : AnnotatedLeaf := [⟨⟨1491884823966381,[2, 1, 5, 12, 9, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨10226061250338760,[2, 7, 1, 3, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨34257875034500587,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3061839583580096,[0, 6, 2, 10, 1, 3, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨23019933345542109,[0, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t16566 : CornerProof.Search := (.branch (2,1) (.branch (1,3) .done (.branch (0,3) (.branch (1,0) (.branch (2,0) .done .done) (.branch (2,0) (.branch (0,1) .done (.branch (2,3) .done (.branch (0,0) .done .done))) .done)) .done)) .done)
def c18158 : Cut := ⟨18158,[(2358079250676146,4716158501352293),(120262041784483484,122030601222490594),(0,14148475504056880),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,0),(2152720621883097,4305441243766194)]⟩
def f18158 : AnnotatedLeaf := [⟨⟨13821856181127549,[4, 7, 0, 8, 5, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨4118290454403010,[2, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨43941646756295895,[2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨2853508252756377,[4, 7, 9, 10, 1, 11, 6]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7322292393345103,[4, 7, 9, 5, 1, 6]⟩,(.rotate 5 .terminal)⟩]
def t18158 : CornerProof.Search := (.branch (0,0) .done (.branch (2,3) (.branch (0,3) (.branch (1,3) .done (.branch (2,2) (.branch (1,0) (.branch (2,0) .done .done) .done) .done)) .done) (.branch (0,3) (.branch (1,0) .done .done) .done)))
def c19178 : Cut := ⟨19178,[(7074237752028440,9432317002704587),(127336279536511924,141484755040568805),(0,14148475504056880),(2719696793371278,4079545190056917),(3229080932824645,3767261088295419),(-2719696793371279,0),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]⟩
def f19178 : AnnotatedLeaf := [⟨⟨14639764263119673,[0, 2, 3, 10, 1, 6, 4, 7]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨12813800114443824,[0, 8, 3, 11, 4, 7]⟩,(.rotate 2 .terminal)⟩,⟨⟨6161972367948120,[0, 8, 3, 10, 1, 6, 4]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨320475717138120,[0, 9, 2, 5, 1, 6, 4]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨38121581575278197,[0, 8, 5, 3, 1, 6, 4, 7]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩]
def t19178 : CornerProof.Search := (.branch (2,0) (.branch (1,3) (.branch (0,3) .done (.branch (1,0) .done (.branch (0,0) .done .done))) (.branch (0,3) .done (.branch (1,2) (.branch (0,1) .done (.branch (0,0) .done .done)) .done))) .done)
def c19356 : Cut := ⟨19356,[(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,4421398595017775),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-10878787173485114,-6799241983428197),(-3229080932824647,-1076360310941549),(-2719696793371279,-2039772595028460),(0,538180155470774)]⟩
def f19356 : AnnotatedLeaf := [⟨⟨1669855044460118,[0, 2, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨24921044797889660,[0, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨13100481815683991,[2, 10, 1, 11, 5, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15999033408836605,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16367178971057559,[0, 9, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t19356 : CornerProof.Search := (.branch (2,1) (.branch (2,0) (.branch (1,0) (.branch (2,3) (.branch (0,1) .done (.branch (1,1) .done (.branch (1,3) .done .done))) .done) (.branch (1,1) .done (.branch (1,3) .done .done))) .done) .done)
def cuts : List Cut := [c11135,c12245,c12509,c12882,c16566,c18158,c19178,c19356]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f11135,t11135,c11135.box),(f12245,t12245,c12245.box),(f12509,t12509,c12509.box),(f12882,t12882,c12882.box),(f16566,t16566,c16566.box),(f18158,t18158,c18158.box),(f19178,t19178,c19178.box),(f19356,t19356,c19356.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check11135 : FifthStrict.CornerKernel.rawCheck f11135 t11135 c11135.box = true := check_of_batch batchCheckOK 0 rfl
theorem area11135 : StrictCut c11135 := physical c11135 f11135 t11135 check11135
theorem check12245 : FifthStrict.CornerKernel.rawCheck f12245 t12245 c12245.box = true := check_of_batch batchCheckOK 1 rfl
theorem area12245 : StrictCut c12245 := physical c12245 f12245 t12245 check12245
theorem check12509 : FifthStrict.CornerKernel.rawCheck f12509 t12509 c12509.box = true := check_of_batch batchCheckOK 2 rfl
theorem area12509 : StrictCut c12509 := physical c12509 f12509 t12509 check12509
theorem check12882 : FifthStrict.CornerKernel.rawCheck f12882 t12882 c12882.box = true := check_of_batch batchCheckOK 3 rfl
theorem area12882 : StrictCut c12882 := physical c12882 f12882 t12882 check12882
theorem check16566 : FifthStrict.CornerKernel.rawCheck f16566 t16566 c16566.box = true := check_of_batch batchCheckOK 4 rfl
theorem area16566 : StrictCut c16566 := physical c16566 f16566 t16566 check16566
theorem check18158 : FifthStrict.CornerKernel.rawCheck f18158 t18158 c18158.box = true := check_of_batch batchCheckOK 5 rfl
theorem area18158 : StrictCut c18158 := physical c18158 f18158 t18158 check18158
theorem check19178 : FifthStrict.CornerKernel.rawCheck f19178 t19178 c19178.box = true := check_of_batch batchCheckOK 6 rfl
theorem area19178 : StrictCut c19178 := physical c19178 f19178 t19178 check19178
theorem check19356 : FifthStrict.CornerKernel.rawCheck f19356 t19356 c19356.box = true := check_of_batch batchCheckOK 7 rfl
theorem area19356 : StrictCut c19356 := physical c19356 f19356 t19356 check19356
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area11135
  · exact area12245
  · exact area12509
  · exact area12882
  · exact area16566
  · exact area18158
  · exact area19178
  · exact area19356
#print axioms covers
end FifthStrict.CloudFourWeightedCorner1034
