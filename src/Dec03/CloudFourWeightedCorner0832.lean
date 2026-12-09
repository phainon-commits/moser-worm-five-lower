import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0832
def c7548 : Cut := ⟨7548,[(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-2719696793371279,0),(-4305441243766195,-3767261088295421),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(-1614540466412324,-1076360310941549)]⟩
def f7548 : AnnotatedLeaf := [⟨⟨13791384379881339,[2, 7, 10, 1, 3, 4, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨22146440863358466,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨32412392827242592,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3707375967445537,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t7548 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) (.branch (0,1) (.branch (1,3) .done (.branch (0,0) .done .done)) .done) .done))
def c7624 : Cut := ⟨7624,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f7624 : AnnotatedLeaf := [⟨⟨3645172325095062,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨17369428224382894,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨12427178060421855,[0, 9, 6, 2, 7, 10, 1, 3, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨38615815428028123,[0, 9, 6, 2, 7, 10, 1, 11, 3, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal (.cut 3 5 true (.side 4 true) .terminal (.cut 1 5 true (.side 11 true) .terminal .terminal))))⟩]
def t7624 : CornerProof.Search := (.branch (2,1) .done (.branch (0,1) (.branch (2,3) .done (.branch (1,0) (.branch (1,3) .done .done) .done)) .done))
def c7762 : Cut := ⟨7762,[(70742377520284405,71921417145622478),(343100530973379353,343984810692382908),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(10878787173485113,16318180760227669),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def f7762 : AnnotatedLeaf := [⟨⟨8488348404755703,[0, 9, 6, 2, 7, 10, 11, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨20389808586110872,[0, 6, 2, 7, 10, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5129308934952675,[0, 9, 6, 2, 7, 3, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨38050128112108683,[2, 7, 1, 3, 5, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩]
def t7762 : CornerProof.Search := (.branch (2,3) (.branch (1,0) (.branch (2,0) .done (.branch (1,3) .done (.branch (0,0) .done .done))) .done) .done)
def c7789 : Cut := ⟨7789,[(70742377520284405,75458536021636699),(35371188760142201,37139748198149311),(0,14148475504056880),(-21757574346970227,-19037877553598949),(-8610882487532389,-7534522176590841),(-21757574346970227,-16318180760227671),(-14716773510904700,-9097041383563420),(-5439393586742557,0),(-8610882487532389,0)]⟩
def f7789 : AnnotatedLeaf := [⟨⟨13866295454643169,[4, 5, 10, 1, 7]⟩,.terminal⟩,⟨⟨17343391852732523,[4, 5, 10, 1, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3196556296603746,[4, 5, 10, 1, 11, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨37651350433948496,[4, 9, 5, 1, 11, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t7789 : CornerProof.Search := (.branch (0,0) .done (.branch (2,1) .done (.branch (1,3) (.branch (2,3) (.branch (0,1) .done .done) .done) .done)))
def c7931 : Cut := ⟨7931,[(58951981266903670,61310060517579817),(318340698841279812,325414936593308252),(0,7074237752028440),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f7931 : AnnotatedLeaf := [⟨⟨13429678329670712,[0, 6, 2, 10, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1440251522561306,[0, 2, 10, 11, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨30039517910926663,[0, 9, 6, 2, 10, 3, 4, 5, 12]⟩,(.cut 3 7 true (.side 10 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨27148146274769253,[0, 9, 2, 10, 11, 4, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t7931 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (2,0) (.branch (1,3) (.branch (0,3) .done .done) .done) .done) .done))
def c8205 : Cut := ⟨8205,[(0,1179039625338073),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(8072702332061613,8610882487532388),(8159090380113834,9518938776799473),(9687242798473936,10225422953944710),(0,2719696793371278),(2152720621883097,4305441243766194)]⟩
def f8205 : AnnotatedLeaf := [⟨⟨15120430424929976,[0, 9, 8, 5, 10, 1, 11, 6, 4, 7]⟩,(.rotate 9 .terminal)⟩,⟨⟨14681314112993823,[0, 9, 2, 5, 3, 1, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨29464658680668809,[0, 8, 5, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 1 4 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨12791190819335326,[0, 9, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t8205 : CornerProof.Search := (.branch (2,1) (.branch (2,3) (.branch (1,1) .done (.branch (0,3) (.branch (1,3) .done .done) .done)) .done) .done)
def c8281 : Cut := ⟨8281,[(58951981266903670,61310060517579817),(325414936593308252,328952055469322472),(1768559438007110,3537118876014220),(0,2719696793371278),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f8281 : AnnotatedLeaf := [⟨⟨9810889090214596,[0, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17096467771787113,[0, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7133379135848763,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨38016858040077461,[0, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t8281 : CornerProof.Search := (.branch (2,1) (.branch (2,3) .done (.branch (0,3) (.branch (1,3) .done (.branch (0,0) .done .done)) .done)) .done)
def c8338 : Cut := ⟨8338,[(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]⟩
def f8338 : AnnotatedLeaf := [⟨⟨16403412788298740,[0, 9, 6, 7, 10, 1, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨18673385455142759,[0, 9, 7, 1, 5, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨30446512070322695,[7, 10, 1, 5, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6534283724163740,[0, 7, 1, 5, 12]⟩,.terminal⟩]
def t8338 : CornerProof.Search := (.branch (2,3) .done (.branch (1,0) (.branch (2,1) .done (.branch (1,1) .done .done)) (.branch (1,1) .done .done)))
def cuts : List Cut := [c7548,c7624,c7762,c7789,c7931,c8205,c8281,c8338]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f7548,t7548,c7548.box),(f7624,t7624,c7624.box),(f7762,t7762,c7762.box),(f7789,t7789,c7789.box),(f7931,t7931,c7931.box),(f8205,t8205,c8205.box),(f8281,t8281,c8281.box),(f8338,t8338,c8338.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check7548 : FifthStrict.CornerKernel.rawCheck f7548 t7548 c7548.box = true := check_of_batch batchCheckOK 0 rfl
theorem area7548 : StrictCut c7548 := physical c7548 f7548 t7548 check7548
theorem check7624 : FifthStrict.CornerKernel.rawCheck f7624 t7624 c7624.box = true := check_of_batch batchCheckOK 1 rfl
theorem area7624 : StrictCut c7624 := physical c7624 f7624 t7624 check7624
theorem check7762 : FifthStrict.CornerKernel.rawCheck f7762 t7762 c7762.box = true := check_of_batch batchCheckOK 2 rfl
theorem area7762 : StrictCut c7762 := physical c7762 f7762 t7762 check7762
theorem check7789 : FifthStrict.CornerKernel.rawCheck f7789 t7789 c7789.box = true := check_of_batch batchCheckOK 3 rfl
theorem area7789 : StrictCut c7789 := physical c7789 f7789 t7789 check7789
theorem check7931 : FifthStrict.CornerKernel.rawCheck f7931 t7931 c7931.box = true := check_of_batch batchCheckOK 4 rfl
theorem area7931 : StrictCut c7931 := physical c7931 f7931 t7931 check7931
theorem check8205 : FifthStrict.CornerKernel.rawCheck f8205 t8205 c8205.box = true := check_of_batch batchCheckOK 5 rfl
theorem area8205 : StrictCut c8205 := physical c8205 f8205 t8205 check8205
theorem check8281 : FifthStrict.CornerKernel.rawCheck f8281 t8281 c8281.box = true := check_of_batch batchCheckOK 6 rfl
theorem area8281 : StrictCut c8281 := physical c8281 f8281 t8281 check8281
theorem check8338 : FifthStrict.CornerKernel.rawCheck f8338 t8338 c8338.box = true := check_of_batch batchCheckOK 7 rfl
theorem area8338 : StrictCut c8338 := physical c8338 f8338 t8338 check8338
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area7548
  · exact area7624
  · exact area7762
  · exact area7789
  · exact area7931
  · exact area8205
  · exact area8281
  · exact area8338
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0832
