import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0025
def c30345 : Cut := ⟨30345,[(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(0,14148475504056880),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]⟩
def f30345 : AnnotatedLeaf := [⟨⟨53030820919858202,[0, 6, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨19026773118069733,[0, 6, 2, 1, 8, 5]⟩,.terminal⟩]
def t30345 : CornerProof.Search := (.branch (1,3) .done .done)
def c30423 : Cut := ⟨30423,[(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,15917034942063990),(20397725950284586,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(8159090380113834,8839014578456653),(-2152720621883098,0)]⟩
def f30423 : AnnotatedLeaf := [⟨⟨39001909201639562,[0, 6, 2, 10, 11, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨33055684836288373,[0, 9, 2, 10, 11, 5]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩]
def t30423 : CornerProof.Search := (.branch (1,0) .done .done)
def c30448 : Cut := ⟨30448,[(61310060517579817,63668139768255964),(28296951008113761,35371188760142201),(3537118876014220,5305678314021330),(-20397725950284588,-19037877553598949),(-11839963420357035,-10763603109415486),(-20397725950284588,-16318180760227671),(-15069044353181680,-12916323731298583),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f30448 : AnnotatedLeaf := [⟨⟨14791985714352014,[5, 10, 1, 7, 4, 0, 9]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨57265608323575921,[5, 6, 10, 1, 7, 12, 4, 0, 9]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t30448 : CornerProof.Search := (.branch (2,1) .done .done)
def c30455 : Cut := ⟨30455,[(61310060517579817,66026219018932111),(28296951008113761,42445426512170641),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-14878550735855193,-8731991847559754),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f30455 : AnnotatedLeaf := [⟨⟨36008696264876711,[2, 10, 1, 11, 7, 4]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨36048897773051224,[4, 5, 10, 1, 11]⟩,.terminal⟩]
def t30455 : CornerProof.Search := (.branch (1,3) .done .done)
def c30456 : Cut := ⟨30456,[(61310060517579817,66026219018932111),(28296951008113761,35371188760142201),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-14233038632337104,-9736212418806172),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]⟩
def f30456 : AnnotatedLeaf := [⟨⟨15823998323158108,[4, 9, 2, 1, 7]⟩,.terminal⟩,⟨⟨56233595714769827,[5, 6, 1, 7, 4, 9]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t30456 : CornerProof.Search := (.branch (1,0) .done .done)
def c30463 : Cut := ⟨30463,[(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(215764251436867428,219301370312881648),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-6852568386039950,0),(-8159090380113836,-5439393586742557),(4305441243766194,5381801554707742)]⟩
def f30463 : AnnotatedLeaf := [⟨⟨46478705030840302,[11, 0, 6, 2, 7, 1, 10]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨25578889007087633,[11, 0, 6, 2, 1, 8, 10]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩]
def t30463 : CornerProof.Search := (.branch (1,1) .done .done)
def c30469 : Cut := ⟨30469,[(63668139768255964,66026219018932111),(28296951008113761,35371188760142201),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-10763603109415486,-9687242798473938),(-19037877553598949,-13598483966856393),(-15069044353181680,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]⟩
def f30469 : AnnotatedLeaf := [⟨⟨59955352432430296,[4, 0, 9, 5, 6, 10, 1, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨12102241605497639,[4, 0, 9, 2, 10, 1, 11, 7]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩]
def t30469 : CornerProof.Search := (.branch (1,0) .done .done)
def c30481 : Cut := ⟨30481,[(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(222838489188895868,224607048626902978),(-21757574346970227,-10878787173485114),(-7534522176590841,-6458161865649292),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,1076360310941548)]⟩
def f30481 : AnnotatedLeaf := [⟨⟨47432587463928515,[0, 6, 2, 12, 1, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨24625006573999420,[2, 7, 12, 1, 8, 10, 11]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t30481 : CornerProof.Search := (.branch (2,0) .done .done)
def cuts : List Cut := [c30345,c30423,c30448,c30455,c30456,c30463,c30469,c30481]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f30345,t30345,c30345.box),(f30423,t30423,c30423.box),(f30448,t30448,c30448.box),(f30455,t30455,c30455.box),(f30456,t30456,c30456.box),(f30463,t30463,c30463.box),(f30469,t30469,c30469.box),(f30481,t30481,c30481.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check30345 : FifthStrict.CornerKernel.rawCheck f30345 t30345 c30345.box = true := check_of_batch batchCheckOK 0 rfl
theorem area30345 : StrictCut c30345 := physical c30345 f30345 t30345 check30345
theorem check30423 : FifthStrict.CornerKernel.rawCheck f30423 t30423 c30423.box = true := check_of_batch batchCheckOK 1 rfl
theorem area30423 : StrictCut c30423 := physical c30423 f30423 t30423 check30423
theorem check30448 : FifthStrict.CornerKernel.rawCheck f30448 t30448 c30448.box = true := check_of_batch batchCheckOK 2 rfl
theorem area30448 : StrictCut c30448 := physical c30448 f30448 t30448 check30448
theorem check30455 : FifthStrict.CornerKernel.rawCheck f30455 t30455 c30455.box = true := check_of_batch batchCheckOK 3 rfl
theorem area30455 : StrictCut c30455 := physical c30455 f30455 t30455 check30455
theorem check30456 : FifthStrict.CornerKernel.rawCheck f30456 t30456 c30456.box = true := check_of_batch batchCheckOK 4 rfl
theorem area30456 : StrictCut c30456 := physical c30456 f30456 t30456 check30456
theorem check30463 : FifthStrict.CornerKernel.rawCheck f30463 t30463 c30463.box = true := check_of_batch batchCheckOK 5 rfl
theorem area30463 : StrictCut c30463 := physical c30463 f30463 t30463 check30463
theorem check30469 : FifthStrict.CornerKernel.rawCheck f30469 t30469 c30469.box = true := check_of_batch batchCheckOK 6 rfl
theorem area30469 : StrictCut c30469 := physical c30469 f30469 t30469 check30469
theorem check30481 : FifthStrict.CornerKernel.rawCheck f30481 t30481 c30481.box = true := check_of_batch batchCheckOK 7 rfl
theorem area30481 : StrictCut c30481 := physical c30481 f30481 t30481 check30481
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area30345
  · exact area30423
  · exact area30448
  · exact area30455
  · exact area30456
  · exact area30463
  · exact area30469
  · exact area30481
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0025
