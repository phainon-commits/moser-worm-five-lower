import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner1032
def c21454 : Cut := ⟨21454,[(0,4716158501352293),(120262041784483484,141484755040568805),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(13598483966856391,21757574346970226),(8610882487532388,16661835675985535),(4079545190056917,5439393586742556),(6458161865649291,8610882487532388)]⟩
def f21454 : AnnotatedLeaf := [⟨⟨33135288805977111,[0, 2, 1, 3, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨38922305231950824,[0, 8, 3, 11, 6, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩]
def t21454 : CornerProof.Search := (.branch (1,3) (.branch (2,1) (.branch (2,3) .done (.branch (0,3) (.branch (0,1) .done (.branch (1,0) (.branch (1,2) (.branch (2,0) (.branch (1,1) .done .done) .done) .done) .done)) .done)) .done) .done)
def c28245 : Cut := ⟨28245,[(61310060517579817,63668139768255964),(334257733783343802,335142013502347357),(3537118876014220,7074237752028440),(5439393586742556,10878787173485113),(-6458161865649292,-5919981710178518),(0,5439393586742556),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]⟩
def f28245 : AnnotatedLeaf := [⟨⟨38257563007996677,[0, 9, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨9967673218333745,[0, 6, 2, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨23832357811597513,[0, 2, 10, 1, 11, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t28245 : CornerProof.Search := (.branch (0,1) .done (.branch (1,1) (.branch (2,3) (.branch (0,0) .done .done) (.branch (1,0) .done (.branch (2,0) (.branch (1,3) .done (.branch (0,3) (.branch (0,0) .done .done) .done)) .done))) .done))
def c29402 : Cut := ⟨29402,[(56593902016227524,66026219018932111),(206921454246831877,208690013684838987),(3537118876014220,5305678314021330),(16318180760227669,19037877553598947),(-7620208023389162,-4305441243766195),(8159090380113834,9518938776799473),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2690900777353873,-2152720621883098)]⟩
def f29402 : AnnotatedLeaf := [⟨⟨26524106613074487,[0, 9, 8, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨28797546477444269,[0, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16735940947409179,[0, 9, 2, 10, 3, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t29402 : CornerProof.Search := (.branch (0,0) (.branch (1,1) (.branch (2,3) .done (.branch (1,3) .done (.branch (2,1) .done (.branch (0,3) (.branch (2,0) (.branch (0,2) (.branch (0,1) .done .done) .done) .done) .done)))) .done) .done)
def c30249 : Cut := ⟨30249,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,14148475504056880),(0,1359848396685639),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]⟩
def f30249 : AnnotatedLeaf := [⟨⟨35546030666517835,[0, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨15547472910524323,[0, 9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨20964090460885777,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩]
def t30249 : CornerProof.Search := (.branch (0,1) .done (.branch (1,1) (.branch (2,0) (.branch (1,0) .done (.branch (1,3) (.branch (0,0) (.branch (2,2) (.branch (2,3) (.branch (0,3) .done .done) .done) .done) .done) .done)) .done) .done))
def c32785 : Cut := ⟨32785,[(61310060517579817,66026219018932111),(127336279536511924,155633230544625685),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-2144658097686194,0),(-21757574346970227,-10878787173485114),(-7706886103257385,-666777020094621),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291)]⟩
def f32785 : AnnotatedLeaf := [⟨⟨39333619490321730,[11, 0, 2, 1, 6, 10]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6014947638340200,[8, 12, 1, 10, 11, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨26709026909266004,[8, 5, 12, 1, 10, 11, 0]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩]
def t32785 : CornerProof.Search := (.branch (2,3) .done (.branch (1,0) (.branch (0,1) .done (.branch (2,1) (.branch (2,0) (.branch (1,1) .done .done) (.branch (1,2) (.branch (0,3) (.branch (1,1) .done .done) .done) .done)) .done)) .done))
def c9835 : Cut := ⟨9835,[(68384298269608258,70742377520284405),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(-6727251943384680,-6458161865649292),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f9835 : AnnotatedLeaf := [⟨⟨21307625616922351,[0, 9, 6, 2, 1, 11, 5, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨22801288604644921,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨12972915675985744,[0, 9, 6, 2, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨14975764140374919,[0, 6, 2, 7, 10, 1, 3, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t9835 : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) .done (.branch (0,0) (.branch (1,3) .done (.branch (2,0) (.branch (1,1) .done (.branch (2,3) .done .done)) (.branch (0,3) (.branch (2,3) .done .done) .done))) .done)))
def c20143 : Cut := ⟨20143,[(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-1359848396685640,0),(2152720621883097,4305441243766194),(-5439393586742557,0),(2152720621883097,6458161865649291),(-1359848396685640,0),(0,2152720621883097)]⟩
def f20143 : AnnotatedLeaf := [⟨⟨27831902386939766,[0, 9, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨11142357340144461,[0, 8, 3, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨29956220929547743,[0, 9, 8, 3, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨3127113381295965,[0, 9, 2, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t20143 : CornerProof.Search := (.branch (2,3) (.branch (2,0) (.branch (0,1) .done (.branch (2,1) .done (.branch (1,0) (.branch (1,3) (.branch (1,2) (.branch (0,3) .done (.branch (0,0) .done .done)) .done) .done) .done))) .done) .done)
def c20565 : Cut := ⟨20565,[(58951981266903670,61310060517579817),(325414936593308252,339563412097365133),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098),(0,2719696793371278),(-6458161865649292,-2152720621883098),(0,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f20565 : AnnotatedLeaf := [⟨⟨3102243495372178,[0, 9, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8800574095036659,[0, 9, 2, 10, 1, 11, 3, 8, 5, 12]⟩,(.cut 3 8 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨30507973132303808,[0, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 10 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨29646803315215288,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t20565 : CornerProof.Search := (.branch (0,1) (.branch (1,0) (.branch (1,1) (.branch (2,0) (.branch (0,3) .done (.branch (0,0) .done (.branch (1,3) .done .done))) .done) (.branch (0,3) .done (.branch (1,3) .done .done))) .done) .done)
def cuts : List Cut := [c21454,c28245,c29402,c30249,c32785,c9835,c20143,c20565]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f21454,t21454,c21454.box),(f28245,t28245,c28245.box),(f29402,t29402,c29402.box),(f30249,t30249,c30249.box),(f32785,t32785,c32785.box),(f9835,t9835,c9835.box),(f20143,t20143,c20143.box),(f20565,t20565,c20565.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check21454 : FifthStrict.CornerKernel.rawCheck f21454 t21454 c21454.box = true := check_of_batch batchCheckOK 0 rfl
theorem area21454 : StrictCut c21454 := physical c21454 f21454 t21454 check21454
theorem check28245 : FifthStrict.CornerKernel.rawCheck f28245 t28245 c28245.box = true := check_of_batch batchCheckOK 1 rfl
theorem area28245 : StrictCut c28245 := physical c28245 f28245 t28245 check28245
theorem check29402 : FifthStrict.CornerKernel.rawCheck f29402 t29402 c29402.box = true := check_of_batch batchCheckOK 2 rfl
theorem area29402 : StrictCut c29402 := physical c29402 f29402 t29402 check29402
theorem check30249 : FifthStrict.CornerKernel.rawCheck f30249 t30249 c30249.box = true := check_of_batch batchCheckOK 3 rfl
theorem area30249 : StrictCut c30249 := physical c30249 f30249 t30249 check30249
theorem check32785 : FifthStrict.CornerKernel.rawCheck f32785 t32785 c32785.box = true := check_of_batch batchCheckOK 4 rfl
theorem area32785 : StrictCut c32785 := physical c32785 f32785 t32785 check32785
theorem check9835 : FifthStrict.CornerKernel.rawCheck f9835 t9835 c9835.box = true := check_of_batch batchCheckOK 5 rfl
theorem area9835 : StrictCut c9835 := physical c9835 f9835 t9835 check9835
theorem check20143 : FifthStrict.CornerKernel.rawCheck f20143 t20143 c20143.box = true := check_of_batch batchCheckOK 6 rfl
theorem area20143 : StrictCut c20143 := physical c20143 f20143 t20143 check20143
theorem check20565 : FifthStrict.CornerKernel.rawCheck f20565 t20565 c20565.box = true := check_of_batch batchCheckOK 7 rfl
theorem area20565 : StrictCut c20565 := physical c20565 f20565 t20565 check20565
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area21454
  · exact area28245
  · exact area29402
  · exact area30249
  · exact area32785
  · exact area9835
  · exact area20143
  · exact area20565
#print axioms covers
end FifthStrict.CloudFourWeightedCorner1032
