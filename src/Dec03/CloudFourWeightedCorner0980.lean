import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0980
def c34144 : Cut := ⟨34144,[(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]⟩
def f34144 : AnnotatedLeaf := [⟨⟨31671155380579253,[0, 8, 5, 10, 1, 11, 3, 7, 12]⟩,(.cut 2 7 true (.side 10 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨40386438657348682,[0, 9, 5, 10, 1, 7]⟩,(.rotate 5 .terminal)⟩]
def t34144 : CornerProof.Search := (.branch (2,1) .done (.branch (0,1) (.branch (2,0) (.branch (1,0) .done (.branch (0,3) (.branch (2,3) .done (.branch (1,3) .done .done)) .done)) .done) .done))
def c34223 : Cut := ⟨34223,[(9432317002704587,11790396253380733),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-5439393586742557,0),(6458161865649291,8610882487532388),(0,5439393586742556),(0,4305441243766194)]⟩
def f34223 : AnnotatedLeaf := [⟨⟨21252292230172656,[4, 0, 2, 5, 1, 11]⟩,(.rotate 1 .terminal)⟩,⟨⟨50805301807755279,[0, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t34223 : CornerProof.Search := (.branch (2,0) (.branch (1,0) (.branch (2,1) (.branch (0,0) .done (.branch (1,1) .done (.branch (2,3) (.branch (1,3) .done .done) .done))) .done) .done) .done)
def c34523 : Cut := ⟨34523,[(16506554754733027,18864634005409174),(332489174345336692,339563412097365133),(14148475504056880,17685594380071100),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(5150626381515262,8610882487532388),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098)]⟩
def f34523 : AnnotatedLeaf := [⟨⟨21760853471902110,[9, 7, 10, 1, 4, 5]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨50296740566025825,[9, 10, 1, 8, 4, 5, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩]
def t34523 : CornerProof.Search := (.branch (2,1) .done (.branch (1,1) (.branch (0,1) (.branch (1,3) (.branch (0,0) (.branch (1,0) .done (.branch (2,3) .done .done)) .done) .done) .done) .done))
def c2645 : Cut := ⟨2645,[(56593902016227524,58951981266903670),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f2645 : AnnotatedLeaf := [⟨⟨31635983316717417,[0, 2, 7, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨33752701224313874,[0, 9, 2, 7, 10, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6668909496896644,[0, 9, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t2645 : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) (.branch (1,1) (.branch (0,1) (.branch (0,0) .done (.branch (2,0) (.branch (2,3) .done .done) .done)) .done) .done) .done))
def c2681 : Cut := ⟨2681,[(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-10878787173485114,-9518938776799475),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8223692535184629)]⟩
def f2681 : AnnotatedLeaf := [⟨⟨6119742006155875,[0, 6, 2, 7, 1, 3, 4, 11]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨24217718821925759,[0, 6, 2, 7, 1, 9, 3, 4, 11]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 4 true (.side 9 true) .terminal .terminal))⟩,⟨⟨41720133209846300,[0, 6, 2, 12, 1, 9, 8, 4, 11]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 11 true) .terminal .terminal))⟩]
def t2681 : CornerProof.Search := (.branch (1,1) .done (.branch (1,3) (.branch (1,0) .done (.branch (0,1) (.branch (2,1) (.branch (2,0) (.branch (2,3) .done .done) .done) .done) .done)) .done))
def c6227 : Cut := ⟨6227,[(14148475504056880,18864634005409174),(311266461089251372,325414936593308252),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f6227 : AnnotatedLeaf := [⟨⟨7455042145963847,[0, 2, 7, 10, 1, 8, 4]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨27164874562192200,[5, 0, 9, 2, 10, 1, 8]⟩,(.cut 1 6 true (.side 9 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨37437677329771888,[0, 2, 7, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t6227 : CornerProof.Search := (.branch (1,0) (.branch (1,3) (.branch (0,0) .done (.branch (1,1) (.branch (2,0) (.branch (0,1) .done (.branch (0,3) .done .done)) .done) .done)) .done) .done)
def c9075 : Cut := ⟨9075,[(70742377520284405,73100456770960552),(343100530973379353,343984810692382908),(0,7074237752028440),(-8839014578456656,-8159090380113836),(-8072702332061615,-7534522176590841),(-10878787173485114,-5439393586742557),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-3229080932824647,0)]⟩
def f9075 : AnnotatedLeaf := [⟨⟨23997562984243935,[0, 6, 2, 7, 1, 11, 5, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨43628058115939085,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨4431972937744914,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t9075 : CornerProof.Search := (.branch (1,3) .done (.branch (1,0) (.branch (0,1) .done (.branch (2,0) .done (.branch (2,1) .done (.branch (1,1) .done (.branch (2,3) .done .done))))) .done))
def c9185 : Cut := ⟨9185,[(0,2358079250676146),(120262041784483484,122030601222490594),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f9185 : AnnotatedLeaf := [⟨⟨11733080463178169,[9, 2, 8, 5, 1, 11, 4, 7, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨2514395340469996,[4, 7, 12, 9, 8, 5, 10, 1, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨57810118234279769,[0, 2, 8, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t9185 : CornerProof.Search := (.branch (2,1) (.branch (0,1) (.branch (1,1) .done (.branch (1,0) .done (.branch (0,0) (.branch (0,3) (.branch (2,3) .done .done) .done) .done))) .done) .done)
def cuts : List Cut := [c34144,c34223,c34523,c2645,c2681,c6227,c9075,c9185]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f34144,t34144,c34144.box),(f34223,t34223,c34223.box),(f34523,t34523,c34523.box),(f2645,t2645,c2645.box),(f2681,t2681,c2681.box),(f6227,t6227,c6227.box),(f9075,t9075,c9075.box),(f9185,t9185,c9185.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check34144 : FifthStrict.CornerKernel.rawCheck f34144 t34144 c34144.box = true := check_of_batch batchCheckOK 0 rfl
theorem area34144 : StrictCut c34144 := physical c34144 f34144 t34144 check34144
theorem check34223 : FifthStrict.CornerKernel.rawCheck f34223 t34223 c34223.box = true := check_of_batch batchCheckOK 1 rfl
theorem area34223 : StrictCut c34223 := physical c34223 f34223 t34223 check34223
theorem check34523 : FifthStrict.CornerKernel.rawCheck f34523 t34523 c34523.box = true := check_of_batch batchCheckOK 2 rfl
theorem area34523 : StrictCut c34523 := physical c34523 f34523 t34523 check34523
theorem check2645 : FifthStrict.CornerKernel.rawCheck f2645 t2645 c2645.box = true := check_of_batch batchCheckOK 3 rfl
theorem area2645 : StrictCut c2645 := physical c2645 f2645 t2645 check2645
theorem check2681 : FifthStrict.CornerKernel.rawCheck f2681 t2681 c2681.box = true := check_of_batch batchCheckOK 4 rfl
theorem area2681 : StrictCut c2681 := physical c2681 f2681 t2681 check2681
theorem check6227 : FifthStrict.CornerKernel.rawCheck f6227 t6227 c6227.box = true := check_of_batch batchCheckOK 5 rfl
theorem area6227 : StrictCut c6227 := physical c6227 f6227 t6227 check6227
theorem check9075 : FifthStrict.CornerKernel.rawCheck f9075 t9075 c9075.box = true := check_of_batch batchCheckOK 6 rfl
theorem area9075 : StrictCut c9075 := physical c9075 f9075 t9075 check9075
theorem check9185 : FifthStrict.CornerKernel.rawCheck f9185 t9185 c9185.box = true := check_of_batch batchCheckOK 7 rfl
theorem area9185 : StrictCut c9185 := physical c9185 f9185 t9185 check9185
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area34144
  · exact area34223
  · exact area34523
  · exact area2645
  · exact area2681
  · exact area6227
  · exact area9075
  · exact area9185
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0980
