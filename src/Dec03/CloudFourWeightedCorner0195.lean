import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0195
def c9639 : Cut := ⟨9639,[(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]⟩
def f9639 : AnnotatedLeaf := [⟨⟨6091236382242441,[0, 9, 6, 2, 7, 1, 11, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨2868226301715491,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨3972291388470336,[0, 6, 2, 7, 1, 11, 3, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨6578291890916088,[0, 6, 2, 7, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨16922082773722993,[0, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 0 4 true (.side 11 true) .terminal .terminal))⟩,⟨⟨35625465300860583,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t9639 : CornerProof.Search := (.branch (1,3) .done .done)
def c9777 : Cut := ⟨9777,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-14278408165199213,-13598483966856393),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f9777 : AnnotatedLeaf := [⟨⟨5717591816421931,[2, 7, 10, 1, 4, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨23147774591214942,[2, 7, 10, 1, 11, 8, 5, 4, 0, 6]⟩,(.rotate 9 .terminal)⟩,⟨⟨7494320524301139,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14438520229223479,[0, 9, 6, 2, 7, 1, 8, 5, 4]⟩,(.rotate 4 .terminal)⟩,⟨⟨10375854062195585,[0, 9, 6, 2, 7, 10, 1, 3, 12, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨10883532814570857,[0, 9, 6, 2, 7, 1, 11, 8, 12, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t9777 : CornerProof.Search := (.branch (1,0) .done .done)
def c10169 : Cut := ⟨10169,[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f10169 : AnnotatedLeaf := [⟨⟨18056023281197910,[2, 7, 10, 1, 4, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨8043065828224282,[0, 2, 1, 3, 5, 12]⟩,.terminal⟩,⟨⟨7010852467993412,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨19025186318766237,[0, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11374566827809552,[0, 6, 2, 1, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨8547899313936539,[0, 2, 1, 5, 12]⟩,.terminal⟩]
def t10169 : CornerProof.Search := (.branch (2,3) .done .done)
def c10223 : Cut := ⟨10223,[(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(0,7074237752028440),(13598483966856391,16318180760227669),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]⟩
def f10223 : AnnotatedLeaf := [⟨⟨24864159578851650,[0, 6, 2, 1, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6482339271636903,[2, 3, 1, 5, 12, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨7609168287970223,[0, 9, 7, 10, 1, 5]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11138277727404489,[0, 9, 6, 2, 10, 1, 5]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13709866907073057,[0, 6, 7, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8253782264991610,[0, 9, 7, 1, 5, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩]
def t10223 : CornerProof.Search := (.branch (1,0) .done .done)
def c10397 : Cut := ⟨10397,[(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(-10878787173485114,-10198862975142295),(-8072702332061615,-7534522176590841),(-11898673470999344,-11558711371827934),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f10397 : AnnotatedLeaf := [⟨⟨7361087553495573,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4681246821513148,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨2112108819880241,[0, 9, 6, 2, 7, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7719292411057375,[0, 9, 6, 2, 10, 1, 8, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨16031083649888476,[0, 9, 6, 2, 7, 1, 11, 3, 5, 4, 12]⟩,(.cut 1 7 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨34152774782093121,[0, 6, 2, 7, 1, 8, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t10397 : CornerProof.Search := (.branch (2,0) .done .done)
def c10474 : Cut := ⟨10474,[(66026219018932111,70742377520284405),(340447691816368688,341331971535372243),(0,7074237752028440),(-6799241983428197,-6459279884256787),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f10474 : AnnotatedLeaf := [⟨⟨475880024356710,[0, 6, 2, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨4281233350933964,[6, 2, 7, 10, 1, 11, 3, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨7091259814808932,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨12579832277136810,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨22530410129483107,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨25098978441208412,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t10474 : CornerProof.Search := (.branch (1,0) .done .done)
def c10510 : Cut := ⟨10510,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(-10878787173485114,-8159090380113836),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f10510 : AnnotatedLeaf := [⟨⟨10796752207543069,[0, 9, 6, 2, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12572084152794778,[0, 9, 6, 2, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7989163161036439,[0, 9, 6, 2, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15079019661291339,[0, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11216720151032334,[6, 2, 1, 11, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨14403854704229973,[0, 9, 6, 2, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t10510 : CornerProof.Search := (.branch (1,0) .done .done)
def c10513 : Cut := ⟨10513,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(-10878787173485114,-8159090380113836),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f10513 : AnnotatedLeaf := [⟨⟨13969164745745692,[0, 9, 6, 2, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2477821430229957,[0, 9, 6, 2, 1, 3, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨2381032949245483,[0, 9, 6, 2, 1, 11, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨15537924502218687,[0, 9, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨18894354841955626,[0, 9, 6, 2, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18797295568532488,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.rotate 3 .terminal)⟩]
def t10513 : CornerProof.Search := (.branch (1,0) .done .done)
def cuts : List Cut := [c9639,c9777,c10169,c10223,c10397,c10474,c10510,c10513]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f9639,t9639,c9639.box),(f9777,t9777,c9777.box),(f10169,t10169,c10169.box),(f10223,t10223,c10223.box),(f10397,t10397,c10397.box),(f10474,t10474,c10474.box),(f10510,t10510,c10510.box),(f10513,t10513,c10513.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check9639 : FifthStrict.CornerKernel.rawCheck f9639 t9639 c9639.box = true := check_of_batch batchCheckOK 0 rfl
theorem area9639 : StrictCut c9639 := physical c9639 f9639 t9639 check9639
theorem check9777 : FifthStrict.CornerKernel.rawCheck f9777 t9777 c9777.box = true := check_of_batch batchCheckOK 1 rfl
theorem area9777 : StrictCut c9777 := physical c9777 f9777 t9777 check9777
theorem check10169 : FifthStrict.CornerKernel.rawCheck f10169 t10169 c10169.box = true := check_of_batch batchCheckOK 2 rfl
theorem area10169 : StrictCut c10169 := physical c10169 f10169 t10169 check10169
theorem check10223 : FifthStrict.CornerKernel.rawCheck f10223 t10223 c10223.box = true := check_of_batch batchCheckOK 3 rfl
theorem area10223 : StrictCut c10223 := physical c10223 f10223 t10223 check10223
theorem check10397 : FifthStrict.CornerKernel.rawCheck f10397 t10397 c10397.box = true := check_of_batch batchCheckOK 4 rfl
theorem area10397 : StrictCut c10397 := physical c10397 f10397 t10397 check10397
theorem check10474 : FifthStrict.CornerKernel.rawCheck f10474 t10474 c10474.box = true := check_of_batch batchCheckOK 5 rfl
theorem area10474 : StrictCut c10474 := physical c10474 f10474 t10474 check10474
theorem check10510 : FifthStrict.CornerKernel.rawCheck f10510 t10510 c10510.box = true := check_of_batch batchCheckOK 6 rfl
theorem area10510 : StrictCut c10510 := physical c10510 f10510 t10510 check10510
theorem check10513 : FifthStrict.CornerKernel.rawCheck f10513 t10513 c10513.box = true := check_of_batch batchCheckOK 7 rfl
theorem area10513 : StrictCut c10513 := physical c10513 f10513 t10513 check10513
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area9639
  · exact area9777
  · exact area10169
  · exact area10223
  · exact area10397
  · exact area10474
  · exact area10510
  · exact area10513
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0195
