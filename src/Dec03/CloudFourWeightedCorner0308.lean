import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0308
def c5116 : Cut := ⟨5116,[(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(8610882487532388,9687242798473936),(-11558711371827934,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(0,2152720621883097)]⟩
def f5116 : AnnotatedLeaf := [⟨⟨22973632571357917,[9, 2, 10, 1, 6, 4, 7, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8446640892865798,[4, 7, 12, 9, 2, 10, 1, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1278269076142742,[9, 2, 10, 1, 11, 6, 4, 7, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨39359051497561476,[9, 8, 5, 1, 11, 4, 7, 12, 0]⟩,(.cut 1 5 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t5116 : CornerProof.Search := (.branch (0,3) (.branch (0,0) .done .done) .done)
def c5162 : Cut := ⟨5162,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f5162 : AnnotatedLeaf := [⟨⟨26471023198174519,[0, 9, 6, 2, 7, 10, 3, 8, 4, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 3 true) .terminal .terminal))⟩,⟨⟨24306479005973709,[0, 9, 6, 2, 7, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨18403374409297973,[0, 6, 2, 7, 10, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2876717424481733,[0, 9, 6, 2, 7, 10, 11, 4, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩]
def t5162 : CornerProof.Search := (.branch (0,0) (.branch (2,3) .done .done) .done)
def c5167 : Cut := ⟨5167,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(12238635570170752,13598483966856391),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f5167 : AnnotatedLeaf := [⟨⟨26471023198174519,[0, 9, 6, 2, 7, 10, 3, 8, 4, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 3 true) .terminal .terminal))⟩,⟨⟨24306479005973709,[0, 9, 6, 2, 7, 3, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨18403374409297973,[0, 6, 2, 7, 10, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2876717424481733,[0, 9, 6, 2, 7, 10, 11, 4, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩]
def t5167 : CornerProof.Search := (.branch (2,3) (.branch (0,0) .done .done) .done)
def c5181 : Cut := ⟨5181,[(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]⟩
def f5181 : AnnotatedLeaf := [⟨⟨22375920737536016,[0, 2, 10, 3, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3208965695160987,[0, 9, 2, 1, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨31379866015445443,[0, 9, 7, 10, 3, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨15092841589785487,[0, 7, 1, 5, 12]⟩,.terminal⟩]
def t5181 : CornerProof.Search := (.branch (2,3) .done (.branch (0,3) .done .done))
def c5211 : Cut := ⟨5211,[(70742377520284405,71921417145622478),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-8610882487532389,-6458161865649292),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f5211 : AnnotatedLeaf := [⟨⟨6819758899330059,[0, 9, 6, 2, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2340281564849553,[0, 9, 6, 2, 1, 11, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18811873214542756,[0, 9, 6, 2, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨44085680359205567,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t5211 : CornerProof.Search := (.branch (2,1) .done (.branch (2,0) .done .done))
def c5489 : Cut := ⟨5489,[(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(0,10611356628042660),(16318180760227669,19037877553598947),(-10763603109415486,-9687242798473938),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def f5489 : AnnotatedLeaf := [⟨⟨42761881274714363,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨11012508136691100,[0, 6, 2, 7, 3, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3284283250095068,[0, 9, 6, 2, 7, 3, 8, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨14998921376427403,[0, 9, 6, 2, 7, 10, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t5489 : CornerProof.Search := (.branch (0,1) .done (.branch (1,3) .done .done))
def c5525 : Cut := ⟨5525,[(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(0,3537118876014220),(-11558711371827934,-10878787173485114),(-8072702332061615,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f5525 : AnnotatedLeaf := [⟨⟨7753583891764792,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨10729895936018829,[0, 6, 2, 10, 1, 3, 12]⟩,.terminal⟩,⟨⟨22718120954585443,[0, 6, 2, 7, 10, 1, 12]⟩,.terminal⟩,⟨⟨30855993255558870,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t5525 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) .done .done))
def c5618 : Cut := ⟨5618,[(74279496396298625,75458536021636699),(346195509989891795,346637649849393573),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(-9418152720738551,-9149062643003164),(-16318180760227671,-14958332363542032),(-10763603109415486,-9790445846382878),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f5618 : AnnotatedLeaf := [⟨⟨38832889684085100,[2, 7, 10, 1, 3, 5, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨15526742949525927,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6674385880712436,[0, 9, 6, 2, 10, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨11023575523604471,[0, 9, 6, 2, 10, 1, 11, 12, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t5618 : CornerProof.Search := (.branch (2,1) .done (.branch (1,1) .done .done))
def cuts : List Cut := [c5116,c5162,c5167,c5181,c5211,c5489,c5525,c5618]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f5116,t5116,c5116.box),(f5162,t5162,c5162.box),(f5167,t5167,c5167.box),(f5181,t5181,c5181.box),(f5211,t5211,c5211.box),(f5489,t5489,c5489.box),(f5525,t5525,c5525.box),(f5618,t5618,c5618.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check5116 : FifthStrict.CornerKernel.rawCheck f5116 t5116 c5116.box = true := check_of_batch batchCheckOK 0 rfl
theorem area5116 : StrictCut c5116 := physical c5116 f5116 t5116 check5116
theorem check5162 : FifthStrict.CornerKernel.rawCheck f5162 t5162 c5162.box = true := check_of_batch batchCheckOK 1 rfl
theorem area5162 : StrictCut c5162 := physical c5162 f5162 t5162 check5162
theorem check5167 : FifthStrict.CornerKernel.rawCheck f5167 t5167 c5167.box = true := check_of_batch batchCheckOK 2 rfl
theorem area5167 : StrictCut c5167 := physical c5167 f5167 t5167 check5167
theorem check5181 : FifthStrict.CornerKernel.rawCheck f5181 t5181 c5181.box = true := check_of_batch batchCheckOK 3 rfl
theorem area5181 : StrictCut c5181 := physical c5181 f5181 t5181 check5181
theorem check5211 : FifthStrict.CornerKernel.rawCheck f5211 t5211 c5211.box = true := check_of_batch batchCheckOK 4 rfl
theorem area5211 : StrictCut c5211 := physical c5211 f5211 t5211 check5211
theorem check5489 : FifthStrict.CornerKernel.rawCheck f5489 t5489 c5489.box = true := check_of_batch batchCheckOK 5 rfl
theorem area5489 : StrictCut c5489 := physical c5489 f5489 t5489 check5489
theorem check5525 : FifthStrict.CornerKernel.rawCheck f5525 t5525 c5525.box = true := check_of_batch batchCheckOK 6 rfl
theorem area5525 : StrictCut c5525 := physical c5525 f5525 t5525 check5525
theorem check5618 : FifthStrict.CornerKernel.rawCheck f5618 t5618 c5618.box = true := check_of_batch batchCheckOK 7 rfl
theorem area5618 : StrictCut c5618 := physical c5618 f5618 t5618 check5618
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area5116
  · exact area5162
  · exact area5167
  · exact area5181
  · exact area5211
  · exact area5489
  · exact area5525
  · exact area5618
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0308
