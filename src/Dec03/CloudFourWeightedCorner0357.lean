import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0357
def c30664 : Cut := ⟨30664,[(58951981266903670,61310060517579817),(148558992792597245,155633230544625685),(5305678314021330,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,-6458161865649292),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]⟩
def f30664 : AnnotatedLeaf := [⟨⟨12830781062939614,[2, 1, 11, 6, 4, 9]⟩,.terminal⟩,⟨⟨23159062413320983,[4, 9, 8, 5, 1, 11, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3085480380085408,[4, 0, 9, 2, 10, 1, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨32982270181581928,[4, 0, 9, 8, 10, 1, 11, 6]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩]
def t30664 : CornerProof.Search := (.branch (1,0) (.branch (1,3) .done .done) .done)
def c30703 : Cut := ⟨30703,[(7074237752028440,9432317002704587),(127336279536511924,137947636164554584),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(3229080932824645,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]⟩
def f30703 : AnnotatedLeaf := [⟨⟨5395700450395642,[0, 2, 5, 10, 1, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨24758994907165378,[0, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨14460300199021895,[0, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 4 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨27442598481345019,[4, 12, 0, 8, 10, 1, 11]⟩,(.rotate 1 .terminal)⟩]
def t30703 : CornerProof.Search := (.branch (2,1) (.branch (1,3) .done .done) .done)
def c30704 : Cut := ⟨30704,[(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,8842797190035550),(-1359848396685640,0),(3229080932824645,4305441243766194),(-4079545190056918,0),(4305441243766194,6458161865649291),(-1359848396685640,0),(0,2152720621883097)]⟩
def f30704 : AnnotatedLeaf := [⟨⟨22802933175113649,[0, 9, 2, 5, 3, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 7 true (.side 2 true) (.cut 1 6 true (.side 5 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨11636317706851555,[0, 9, 8, 5, 3, 10, 1, 11, 4, 7]⟩,(.cut 2 7 true (.side 5 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨26583057768923937,[0, 9, 8, 3, 10, 1, 11, 6, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩,⟨⟨11035285387038792,[0, 9, 8, 10, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t30704 : CornerProof.Search := (.branch (1,3) (.branch (1,0) .done .done) .done)
def c30814 : Cut := ⟨30814,[(4716158501352293,9432317002704587),(120262041784483484,141484755040568805),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(4305441243766194,6458161865649291),(0,5439393586742556),(4305441243766194,8610882487532388),(-2719696793371279,0),(-1076360310941549,0)]⟩
def f30814 : AnnotatedLeaf := [⟨⟨4313343075215050,[0, 9, 8, 10, 1, 6, 4]⟩,.terminal⟩,⟨⟨18203597738043170,[0, 9, 8, 10, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨25378342825611354,[0, 9, 8, 5, 10, 1, 6, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨24162310399058360,[0, 9, 2, 3, 10, 1, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 2 true (.side 9 true) .terminal .terminal) .terminal)⟩]
def t30814 : CornerProof.Search := (.branch (1,0) (.branch (1,3) .done .done) .done)
def c30849 : Cut := ⟨30849,[(56593902016227524,66026219018932111),(206921454246831877,208690013684838987),(5305678314021330,7074237752028440),(12238635570170752,14958332363542030),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f30849 : AnnotatedLeaf := [⟨⟨14412296669313226,[0, 9, 8, 10, 1, 3, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8050346463511,[0, 9, 2, 10, 1, 3, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨24349303266456014,[0, 9, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨33287943755695183,[8, 10, 1, 6, 12, 0, 9, 7]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩]
def t30849 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) .done .done))
def c30920 : Cut := ⟨30920,[(63668139768255964,66026219018932111),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(6799241983428195,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f30920 : AnnotatedLeaf := [⟨⟨5906521207497043,[0, 2, 10, 1, 3, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨29796866310865026,[8, 10, 1, 11, 6, 12, 0, 9, 7]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨13052517844234631,[0, 9, 7, 8, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨23301688675331234,[0, 9, 2, 10, 1, 3, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t30920 : CornerProof.Search := (.branch (0,3) (.branch (1,0) .done .done) .done)
def c30936 : Cut := ⟨30936,[(0,4716158501352293),(113187804032455044,127336279536511924),(0,3537118876014220),(2719696793371278,5439393586742556),(8610882487532388,11569112615311331),(0,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291)]⟩
def f30936 : AnnotatedLeaf := [⟨⟨20095279151261147,[4, 0, 8, 1, 11, 6]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4677510486465846,[0, 5, 10, 11, 6, 4]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨39178236368035787,[0, 2, 5, 10, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8106568032165153,[0, 2, 10, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t30936 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done .done) .done)
def c30973 : Cut := ⟨30973,[(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-12238635570170754,-10878787173485114),(-6458161865649292,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f30973 : AnnotatedLeaf := [⟨⟨9514835637250969,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨28000813485647103,[2, 10, 1, 8, 5, 12, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨27014462909491716,[0, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7527482005538146,[2, 7, 1, 4, 12, 9, 6]⟩,(.rotate 3 .terminal)⟩]
def t30973 : CornerProof.Search := (.branch (0,1) .done (.branch (0,0) .done .done))
def cuts : List Cut := [c30664,c30703,c30704,c30814,c30849,c30920,c30936,c30973]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f30664,t30664,c30664.box),(f30703,t30703,c30703.box),(f30704,t30704,c30704.box),(f30814,t30814,c30814.box),(f30849,t30849,c30849.box),(f30920,t30920,c30920.box),(f30936,t30936,c30936.box),(f30973,t30973,c30973.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check30664 : FifthStrict.CornerKernel.rawCheck f30664 t30664 c30664.box = true := check_of_batch batchCheckOK 0 rfl
theorem area30664 : StrictCut c30664 := physical c30664 f30664 t30664 check30664
theorem check30703 : FifthStrict.CornerKernel.rawCheck f30703 t30703 c30703.box = true := check_of_batch batchCheckOK 1 rfl
theorem area30703 : StrictCut c30703 := physical c30703 f30703 t30703 check30703
theorem check30704 : FifthStrict.CornerKernel.rawCheck f30704 t30704 c30704.box = true := check_of_batch batchCheckOK 2 rfl
theorem area30704 : StrictCut c30704 := physical c30704 f30704 t30704 check30704
theorem check30814 : FifthStrict.CornerKernel.rawCheck f30814 t30814 c30814.box = true := check_of_batch batchCheckOK 3 rfl
theorem area30814 : StrictCut c30814 := physical c30814 f30814 t30814 check30814
theorem check30849 : FifthStrict.CornerKernel.rawCheck f30849 t30849 c30849.box = true := check_of_batch batchCheckOK 4 rfl
theorem area30849 : StrictCut c30849 := physical c30849 f30849 t30849 check30849
theorem check30920 : FifthStrict.CornerKernel.rawCheck f30920 t30920 c30920.box = true := check_of_batch batchCheckOK 5 rfl
theorem area30920 : StrictCut c30920 := physical c30920 f30920 t30920 check30920
theorem check30936 : FifthStrict.CornerKernel.rawCheck f30936 t30936 c30936.box = true := check_of_batch batchCheckOK 6 rfl
theorem area30936 : StrictCut c30936 := physical c30936 f30936 t30936 check30936
theorem check30973 : FifthStrict.CornerKernel.rawCheck f30973 t30973 c30973.box = true := check_of_batch batchCheckOK 7 rfl
theorem area30973 : StrictCut c30973 := physical c30973 f30973 t30973 check30973
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area30664
  · exact area30703
  · exact area30704
  · exact area30814
  · exact area30849
  · exact area30920
  · exact area30936
  · exact area30973
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0357
