import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0764
def c9210 : Cut := ⟨9210,[(61310060517579817,63668139768255964),(208468943755088098,208690013684838987),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(6799241983428195,7479166181771014),(-9149062643003164,-8610882487532389),(2039772595028458,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def f9210 : AnnotatedLeaf := [⟨⟨1833078755223183,[0, 2, 10, 1, 6, 12]⟩,.terminal⟩,⟨⟨16759760000728039,[0, 9, 2, 10, 1, 6, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨22746245321768823,[0, 9, 7, 8, 10, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8743182463971439,[0, 9, 7, 8, 1, 6, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨5396157877398295,[0, 9, 7, 8, 3, 11, 6, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨16579169618838154,[0, 9, 7, 8, 10, 1, 6, 12]⟩,(.rotate 6 .terminal)⟩]
def t9210 : CornerProof.Search := (.branch (0,1) .done (.branch (1,0) .done (.branch (0,0) (.branch (2,3) .done .done) .done)))
def c9434 : Cut := ⟨9434,[(66026219018932111,70742377520284405),(345753370130390018,346637649849393573),(0,14148475504056880),(-5439393586742557,0),(-9687242798473938,-8610882487532389),(-5439393586742557,0),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f9434 : AnnotatedLeaf := [⟨⟨5206536018051014,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨5128437619654006,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨31703250945530908,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨9710683503813128,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨11597130565025446,[0, 9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨8711555385853431,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t9434 : CornerProof.Search := (.branch (2,3) (.branch (0,3) .done (.branch (2,2) (.branch (2,1) .done .done) .done)) .done)
def c9519 : Cut := ⟨9519,[(58951981266903670,61310060517579817),(88427971900355503,91965090776369723),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f9519 : AnnotatedLeaf := [⟨⟨12737785490367089,[0, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12718388450723810,[0, 9, 2, 10, 1, 3, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨449351156869869,[0, 9, 5, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨32351433936477790,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3306919494766373,[0, 9, 8, 5, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨10493715508723002,[0, 8, 5, 1, 7, 12]⟩,(.rotate 1 .terminal)⟩]
def t9519 : CornerProof.Search := (.branch (0,3) .done (.branch (1,0) .done (.branch (0,0) (.branch (2,0) .done .done) .done)))
def c9814 : Cut := ⟨9814,[(66026219018932111,67205258644270184),(339563412097365133,343100530973379353),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-5919981710178518,-5381801554707744),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f9814 : AnnotatedLeaf := [⟨⟨7791170942045997,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨13518025551735577,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8973247382728230,[0, 9, 6, 2, 10, 1, 8, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨20670886257918890,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨1775649358953762,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨19328614544545477,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t9814 : CornerProof.Search := (.branch (2,3) (.branch (1,3) .done .done) (.branch (0,3) .done (.branch (0,0) .done .done)))
def c9868 : Cut := ⟨9868,[(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,5305678314021330),(-12238635570170754,-10878787173485114),(-7534522176590841,-6458161865649292),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f9868 : AnnotatedLeaf := [⟨⟨6133256269935757,[0, 9, 6, 2, 10, 1, 3, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨23082782915873562,[0, 6, 2, 7, 1, 11, 8, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨12769715291181135,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨9988855648921634,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨12449219109365812,[0, 9, 6, 2, 7, 1, 3, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨7633764802650033,[0, 6, 2, 7, 10, 1, 11, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t9868 : CornerProof.Search := (.branch (1,1) (.branch (0,3) (.branch (1,0) (.branch (0,0) .done .done) .done) .done) .done)
def c10000 : Cut := ⟨10000,[(0,2358079250676146),(122030601222490594,123799160660497704),(0,14148475504056880),(-16318180760227671,-10878787173485114),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,6458161865649291)]⟩
def f10000 : AnnotatedLeaf := [⟨⟨6256992116875558,[0, 2, 3, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 3 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨13340312474774883,[0, 2, 5, 10, 1, 6, 4, 7]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨36141246821486579,[7, 0, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨8143343337715007,[0, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 10 true) (.cut 0 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨2516186617683998,[7, 0, 2, 3, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩,⟨⟨5659512669391908,[7, 0, 2, 5, 10, 1, 11, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩]
def t10000 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done (.branch (1,3) .done (.branch (1,1) .done .done))) .done)
def c10167 : Cut := ⟨10167,[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-2152720621883098,0),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f10167 : AnnotatedLeaf := [⟨⟨18056023281197910,[2, 7, 10, 1, 4, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨8043065828224282,[0, 2, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨7010852467993412,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨19025186318766237,[0, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11374566827809552,[0, 6, 2, 1, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨8547899313936539,[0, 2, 1, 5, 12]⟩,.terminal⟩]
def t10167 : CornerProof.Search := (.branch (2,3) .done (.branch (0,3) .done (.branch (1,3) .done (.branch (2,0) .done .done))))
def c10546 : Cut := ⟨10546,[(68384298269608258,70742377520284405),(343100530973379353,343984810692382908),(0,7074237752028440),(-1359848396685640,0),(-8072702332061615,-7534522176590841),(-5439393586742557,0),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-4305441243766195,0)]⟩
def f10546 : AnnotatedLeaf := [⟨⟨59803335540453,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨8412159541090958,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨121409552085538,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨10321123807829111,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨10050959927557207,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨43092137873824666,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t10546 : CornerProof.Search := (.branch (1,0) (.branch (2,1) .done (.branch (0,1) (.branch (1,1) .done .done) .done)) .done)
def cuts : List Cut := [c9210,c9434,c9519,c9814,c9868,c10000,c10167,c10546]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f9210,t9210,c9210.box),(f9434,t9434,c9434.box),(f9519,t9519,c9519.box),(f9814,t9814,c9814.box),(f9868,t9868,c9868.box),(f10000,t10000,c10000.box),(f10167,t10167,c10167.box),(f10546,t10546,c10546.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check9210 : FifthStrict.CornerKernel.rawCheck f9210 t9210 c9210.box = true := check_of_batch batchCheckOK 0 rfl
theorem area9210 : StrictCut c9210 := physical c9210 f9210 t9210 check9210
theorem check9434 : FifthStrict.CornerKernel.rawCheck f9434 t9434 c9434.box = true := check_of_batch batchCheckOK 1 rfl
theorem area9434 : StrictCut c9434 := physical c9434 f9434 t9434 check9434
theorem check9519 : FifthStrict.CornerKernel.rawCheck f9519 t9519 c9519.box = true := check_of_batch batchCheckOK 2 rfl
theorem area9519 : StrictCut c9519 := physical c9519 f9519 t9519 check9519
theorem check9814 : FifthStrict.CornerKernel.rawCheck f9814 t9814 c9814.box = true := check_of_batch batchCheckOK 3 rfl
theorem area9814 : StrictCut c9814 := physical c9814 f9814 t9814 check9814
theorem check9868 : FifthStrict.CornerKernel.rawCheck f9868 t9868 c9868.box = true := check_of_batch batchCheckOK 4 rfl
theorem area9868 : StrictCut c9868 := physical c9868 f9868 t9868 check9868
theorem check10000 : FifthStrict.CornerKernel.rawCheck f10000 t10000 c10000.box = true := check_of_batch batchCheckOK 5 rfl
theorem area10000 : StrictCut c10000 := physical c10000 f10000 t10000 check10000
theorem check10167 : FifthStrict.CornerKernel.rawCheck f10167 t10167 c10167.box = true := check_of_batch batchCheckOK 6 rfl
theorem area10167 : StrictCut c10167 := physical c10167 f10167 t10167 check10167
theorem check10546 : FifthStrict.CornerKernel.rawCheck f10546 t10546 c10546.box = true := check_of_batch batchCheckOK 7 rfl
theorem area10546 : StrictCut c10546 := physical c10546 f10546 t10546 check10546
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area9210
  · exact area9434
  · exact area9519
  · exact area9814
  · exact area9868
  · exact area10000
  · exact area10167
  · exact area10546
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0764
