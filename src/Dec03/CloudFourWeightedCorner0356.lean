import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0356
def c30353 : Cut := ⟨30353,[(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-8072702332061615),(5439393586742556,6799241983428195),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]⟩
def f30353 : AnnotatedLeaf := [⟨⟨11642947354148068,[0, 9, 6, 2, 7, 10, 1, 3, 8, 4, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨20096615367188371,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16959377245421856,[0, 6, 2, 7, 1, 11, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨23358654071169640,[0, 6, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t30353 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done .done) .done)
def c30366 : Cut := ⟨30366,[(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(-10763603109415486,-8610882487532389),(5439393586742556,21757574346970226),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,-6458161865649292)]⟩
def f30366 : AnnotatedLeaf := [⟨⟨22132652570681715,[0, 9, 2, 10, 3, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨1254705378201211,[9, 2, 10, 11, 3, 4, 0]⟩,.terminal⟩,⟨⟨21806058082945864,[0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨26864178006099145,[0, 9, 2, 10, 1, 4]⟩,(.rotate 1 .terminal)⟩]
def t30366 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) .done .done))
def c30461 : Cut := ⟨30461,[(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(219301370312881648,222838489188895868),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-8159090380113836,0),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f30461 : AnnotatedLeaf := [⟨⟨10101018328084396,[0, 6, 2, 12, 1, 8, 4, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨33001502497545839,[0, 6, 2, 7, 12, 1, 8, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨6760375522327221,[11, 6, 2, 7, 1, 4, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨22194697689970478,[0, 6, 2, 7, 1, 8, 4, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t30461 : CornerProof.Search := (.branch (1,3) (.branch (2,3) .done .done) .done)
def c30557 : Cut := ⟨30557,[(60131020892241743,61310060517579817),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(10198862975142293,10538825074313703),(-6458161865649292,-4305441243766195),(0,339962099171409),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f30557 : AnnotatedLeaf := [⟨⟨22649051588972268,[0, 9, 2, 5, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3212907533785238,[0, 8, 2, 5, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨14072087619759849,[0, 9, 2, 5, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨32123547295410578,[0, 2, 5, 10, 1, 11, 7, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩]
def t30557 : CornerProof.Search := (.branch (0,3) .done (.branch (0,1) .done .done))
def c30642 : Cut := ⟨30642,[(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-2719696793371279,0),(8610882487532388,12757584454512730),(-8159090380113836,0),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]⟩
def f30642 : AnnotatedLeaf := [⟨⟨16010127484071312,[9, 0, 2, 5, 1, 11, 4, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩,⟨⟨14586665166188312,[9, 0, 1, 11, 4, 7, 12]⟩,(.cut 2 5 true (.side 11 true) .terminal .terminal)⟩,⟨⟨28932544909924900,[9, 0, 2, 1, 11, 6, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨12528256477743411,[9, 0, 8, 5, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩]
def t30642 : CornerProof.Search := (.branch (2,1) (.branch (0,3) .done .done) .done)
def c30657 : Cut := ⟨30657,[(56593902016227524,58951981266903670),(148558992792597245,162707468296654125),(0,7074237752028440),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-14273644527729357,-9162484090468667),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f30657 : AnnotatedLeaf := [⟨⟨7026515266905804,[0, 8, 5, 10, 1, 4]⟩,.terminal⟩,⟨⟨27678687838099609,[0, 9, 2, 10, 1, 6, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13108803603095921,[0, 8, 10, 1, 4]⟩,.terminal⟩,⟨⟨24243587329826600,[0, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t30657 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) .done .done))
def c30658 : Cut := ⟨30658,[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-16770193724171950,-9320239060519962),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f30658 : AnnotatedLeaf := [⟨⟨25733231257427698,[9, 8, 5, 1, 6, 4]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨8704459145281020,[9, 2, 1, 11, 6, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨11540353060436506,[0, 2, 10, 1, 6, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨26079550574782709,[0, 8, 1, 6, 4]⟩,.terminal⟩]
def t30658 : CornerProof.Search := (.branch (1,0) (.branch (0,0) .done .done) .done)
def c30660 : Cut := ⟨30660,[(56593902016227524,58951981266903670),(205152894808824767,212227132560853208),(0,7074237752028440),(-8159090380113836,0),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f30660 : AnnotatedLeaf := [⟨⟨4058328876327563,[8, 10, 1, 3, 4, 12, 0, 7]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9223657168754383,[0, 7, 2, 1, 3, 5, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨25241454246962311,[4, 0, 7, 8, 1, 11]⟩,(.rotate 3 .terminal)⟩,⟨⟨33534153745883677,[9, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t30660 : CornerProof.Search := (.branch (1,0) .done (.branch (2,3) .done .done))
def cuts : List Cut := [c30353,c30366,c30461,c30557,c30642,c30657,c30658,c30660]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f30353,t30353,c30353.box),(f30366,t30366,c30366.box),(f30461,t30461,c30461.box),(f30557,t30557,c30557.box),(f30642,t30642,c30642.box),(f30657,t30657,c30657.box),(f30658,t30658,c30658.box),(f30660,t30660,c30660.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check30353 : FifthStrict.CornerKernel.rawCheck f30353 t30353 c30353.box = true := check_of_batch batchCheckOK 0 rfl
theorem area30353 : StrictCut c30353 := physical c30353 f30353 t30353 check30353
theorem check30366 : FifthStrict.CornerKernel.rawCheck f30366 t30366 c30366.box = true := check_of_batch batchCheckOK 1 rfl
theorem area30366 : StrictCut c30366 := physical c30366 f30366 t30366 check30366
theorem check30461 : FifthStrict.CornerKernel.rawCheck f30461 t30461 c30461.box = true := check_of_batch batchCheckOK 2 rfl
theorem area30461 : StrictCut c30461 := physical c30461 f30461 t30461 check30461
theorem check30557 : FifthStrict.CornerKernel.rawCheck f30557 t30557 c30557.box = true := check_of_batch batchCheckOK 3 rfl
theorem area30557 : StrictCut c30557 := physical c30557 f30557 t30557 check30557
theorem check30642 : FifthStrict.CornerKernel.rawCheck f30642 t30642 c30642.box = true := check_of_batch batchCheckOK 4 rfl
theorem area30642 : StrictCut c30642 := physical c30642 f30642 t30642 check30642
theorem check30657 : FifthStrict.CornerKernel.rawCheck f30657 t30657 c30657.box = true := check_of_batch batchCheckOK 5 rfl
theorem area30657 : StrictCut c30657 := physical c30657 f30657 t30657 check30657
theorem check30658 : FifthStrict.CornerKernel.rawCheck f30658 t30658 c30658.box = true := check_of_batch batchCheckOK 6 rfl
theorem area30658 : StrictCut c30658 := physical c30658 f30658 t30658 check30658
theorem check30660 : FifthStrict.CornerKernel.rawCheck f30660 t30660 c30660.box = true := check_of_batch batchCheckOK 7 rfl
theorem area30660 : StrictCut c30660 := physical c30660 f30660 t30660 check30660
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area30353
  · exact area30366
  · exact area30461
  · exact area30557
  · exact area30642
  · exact area30657
  · exact area30658
  · exact area30660
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0356
