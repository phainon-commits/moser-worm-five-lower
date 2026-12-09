import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0408
def c3256 : Cut := ⟨3256,[(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]⟩
def f3256 : AnnotatedLeaf := [⟨⟨971323757552311,[0, 9, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17777434013011714,[0, 9, 2, 3, 11, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩,⟨⟨4712097915431270,[0, 9, 8, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨5424152540912406,[0, 9, 8, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩,⟨⟨4920792416320609,[0, 8, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨38251793394699623,[0, 9, 8, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 7 true (.side 8 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩]
def t3256 : CornerProof.Search := (.branch (0,3) (.branch (1,3) .done .done) .done)
def c3262 : Cut := ⟨3262,[(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(10763603109415485,12916323731298582),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]⟩
def f3262 : AnnotatedLeaf := [⟨⟨1606334837439994,[0, 9, 1, 11, 4, 7, 12]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩,⟨⟨5792942880645900,[0, 2, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨13744401473218725,[0, 8, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨31592090361228415,[0, 9, 8, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩,⟨⟨9825588777166328,[0, 9, 1, 11, 6, 4, 7, 12]⟩,(.cut 3 7 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9496235708228570,[0, 9, 8, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t3262 : CornerProof.Search := (.branch (0,1) (.branch (1,3) .done .done) .done)
def c3405 : Cut := ⟨3405,[(70742377520284405,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-8610882487532389,-7534522176590841),(-10878787173485114,-9518938776799475),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f3405 : AnnotatedLeaf := [⟨⟨552264821584068,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4496757330967787,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5766715213426559,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨29830726924710116,[6, 2, 7, 10, 1, 11, 8, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨14593558930803480,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨16817570816435923,[0, 9, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t3405 : CornerProof.Search := (.branch (2,1) (.branch (0,3) .done .done) .done)
def c3545 : Cut := ⟨3545,[(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(1768559438007110,3537118876014220),(-12918559768513574,-12238635570170754),(-7534522176590841,-6458161865649292),(-13598483966856393,-12238635570170754),(-8610882487532389,-8476337448664696),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f3545 : AnnotatedLeaf := [⟨⟨5357335268700628,[0, 9, 6, 2, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5346084988589830,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8668804335843918,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨12224313955436043,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨28360893670096431,[0, 6, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨12100161819261084,[0, 6, 2, 7, 1, 3, 5, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩]
def t3545 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) .done .done))
def c3721 : Cut := ⟨3721,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f3721 : AnnotatedLeaf := [⟨⟨10862439528320883,[0, 9, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨6693134755584811,[0, 9, 6, 2, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8168675977507242,[0, 9, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨18660103852807178,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14891314931114161,[0, 6, 2, 7, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨12781924992593657,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t3721 : CornerProof.Search := (.branch (2,0) .done (.branch (0,0) .done .done))
def c4194 : Cut := ⟨4194,[(61310060517579817,66026219018932111),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(-8159090380113836,-5439393586742557),(-4843621399236970,-4305441243766195),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-1076360310941549,0)]⟩
def f4194 : AnnotatedLeaf := [⟨⟨10530963787438784,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11640365674671458,[0, 6, 2, 10, 1, 3, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3739002906420909,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨17678677261264205,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9932567911475077,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨18536016496657500,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t4194 : CornerProof.Search := (.branch (0,3) .done (.branch (1,3) .done .done))
def c4196 : Cut := ⟨4196,[(66026219018932111,75458536021636699),(345753370130390018,346637649849393573),(0,14148475504056880),(-21757574346970227,-19037877553598949),(-9687242798473938,-9149062643003164),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f4196 : AnnotatedLeaf := [⟨⟨5521039812761517,[4, 6, 2, 7, 1, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1455316025845812,[4, 6, 2, 7, 1, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9701101131132093,[2, 7, 10, 1, 5, 4, 6]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20881166221378959,[4, 6, 2, 7, 1, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨24796640989583924,[4, 0, 6, 2, 7, 1, 8, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9702329857225628,[2, 7, 1, 4, 9, 6]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩]
def t4196 : CornerProof.Search := (.branch (0,0) .done (.branch (1,0) .done .done))
def c4556 : Cut := ⟨4556,[(70152857707615368,70742377520284405),(343984810692382908,344426950551884685),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-7534522176590841,-7265432098855454),(-10878787173485114,-8159090380113836),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f4556 : AnnotatedLeaf := [⟨⟨2380708039172933,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨12746050699838236,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨2630104416169784,[0, 6, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨14347285515338673,[0, 6, 2, 7, 1, 11, 8, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨35836636493314601,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨4116808874093706,[0, 6, 2, 10, 1, 11, 3, 8, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t4556 : CornerProof.Search := (.branch (1,1) (.branch (2,1) .done .done) .done)
def cuts : List Cut := [c3256,c3262,c3405,c3545,c3721,c4194,c4196,c4556]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f3256,t3256,c3256.box),(f3262,t3262,c3262.box),(f3405,t3405,c3405.box),(f3545,t3545,c3545.box),(f3721,t3721,c3721.box),(f4194,t4194,c4194.box),(f4196,t4196,c4196.box),(f4556,t4556,c4556.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check3256 : FifthStrict.CornerKernel.rawCheck f3256 t3256 c3256.box = true := check_of_batch batchCheckOK 0 rfl
theorem area3256 : StrictCut c3256 := physical c3256 f3256 t3256 check3256
theorem check3262 : FifthStrict.CornerKernel.rawCheck f3262 t3262 c3262.box = true := check_of_batch batchCheckOK 1 rfl
theorem area3262 : StrictCut c3262 := physical c3262 f3262 t3262 check3262
theorem check3405 : FifthStrict.CornerKernel.rawCheck f3405 t3405 c3405.box = true := check_of_batch batchCheckOK 2 rfl
theorem area3405 : StrictCut c3405 := physical c3405 f3405 t3405 check3405
theorem check3545 : FifthStrict.CornerKernel.rawCheck f3545 t3545 c3545.box = true := check_of_batch batchCheckOK 3 rfl
theorem area3545 : StrictCut c3545 := physical c3545 f3545 t3545 check3545
theorem check3721 : FifthStrict.CornerKernel.rawCheck f3721 t3721 c3721.box = true := check_of_batch batchCheckOK 4 rfl
theorem area3721 : StrictCut c3721 := physical c3721 f3721 t3721 check3721
theorem check4194 : FifthStrict.CornerKernel.rawCheck f4194 t4194 c4194.box = true := check_of_batch batchCheckOK 5 rfl
theorem area4194 : StrictCut c4194 := physical c4194 f4194 t4194 check4194
theorem check4196 : FifthStrict.CornerKernel.rawCheck f4196 t4196 c4196.box = true := check_of_batch batchCheckOK 6 rfl
theorem area4196 : StrictCut c4196 := physical c4196 f4196 t4196 check4196
theorem check4556 : FifthStrict.CornerKernel.rawCheck f4556 t4556 c4556.box = true := check_of_batch batchCheckOK 7 rfl
theorem area4556 : StrictCut c4556 := physical c4556 f4556 t4556 check4556
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area3256
  · exact area3262
  · exact area3405
  · exact area3545
  · exact area3721
  · exact area4194
  · exact area4196
  · exact area4556
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0408
