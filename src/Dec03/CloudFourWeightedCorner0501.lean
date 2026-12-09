import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0501
def c29380 : Cut := ⟨29380,[(0,4716158501352293),(113187804032455044,127336279536511924),(0,3537118876014220),(10878787173485113,19037877553598947),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]⟩
def f29380 : AnnotatedLeaf := [⟨⟨34413615384079895,[0, 9, 8, 5, 10, 1, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨2169741850573954,[0, 9, 2, 10, 1, 6, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨35474236803274085,[0, 9, 2, 10, 1, 6, 4, 7]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t29380 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) (.branch (1,1) .done .done) .done))
def c29409 : Cut := ⟨29409,[(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(0,3537118876014220),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(-1076360310941549,0)]⟩
def f29409 : AnnotatedLeaf := [⟨⟨42073535470480804,[0, 2, 10, 3, 6, 12]⟩,.terminal⟩,⟨⟨22134717259058401,[0, 7, 8, 3, 4, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨7849341308388730,[0, 7, 8, 10, 3, 6, 12]⟩,(.rotate 5 .terminal)⟩]
def t29409 : CornerProof.Search := (.branch (0,0) (.branch (2,3) .done (.branch (2,1) .done .done)) .done)
def c29464 : Cut := ⟨29464,[(16506554754733027,18864634005409174),(141484755040568805,162707468296654125),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(6458161865649291,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]⟩
def f29464 : AnnotatedLeaf := [⟨⟨15380268956109240,[0, 9, 2, 1, 11, 6, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨25193051864010342,[0, 2, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨31484273217808353,[0, 8, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t29464 : CornerProof.Search := (.branch (1,0) .done (.branch (2,1) (.branch (2,0) .done .done) .done))
def c29749 : Cut := ⟨29749,[(66026219018932111,75458536021636699),(309497901651244261,311266461089251372),(0,7074237752028440),(10878787173485113,19037877553598947),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f29749 : AnnotatedLeaf := [⟨⟨1527938405777870,[0, 7, 10, 3, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4729318810985887,[0, 6, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨65800336821164177,[0, 9, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t29749 : CornerProof.Search := (.branch (2,1) .done (.branch (1,3) .done (.branch (2,3) .done .done)))
def c29803 : Cut := ⟨29803,[(66026219018932111,70742377520284405),(318340698841279812,321877817717294032),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(9518938776799473,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f29803 : AnnotatedLeaf := [⟨⟨7792950973000345,[0, 2, 1, 11, 5, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7554380456874158,[0, 9, 6, 2, 1, 3, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨56710262608053432,[0, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t29803 : CornerProof.Search := (.branch (2,1) (.branch (2,3) .done (.branch (0,3) .done .done)) .done)
def c29839 : Cut := ⟨29839,[(63668139768255964,66026219018932111),(311266461089251372,325414936593308252),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(10878787173485113,13598483966856391),(-12042956147945341,-8610882487532389),(2719696793371278,4079545190056917),(-1076360310941549,0)]⟩
def f29839 : AnnotatedLeaf := [⟨⟨6494492950769737,[0, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13688317102167882,[0, 9, 2, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨51874783984990315,[0, 2, 1, 3, 11, 4, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def t29839 : CornerProof.Search := (.branch (2,1) (.branch (0,3) .done (.branch (2,0) .done .done)) .done)
def c29843 : Cut := ⟨29843,[(63668139768255964,66026219018932111),(321877817717294032,339563412097365133),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-8610882487532389,-5304422507350113),(2719696793371278,4079545190056917),(-1076360310941549,0)]⟩
def f29843 : AnnotatedLeaf := [⟨⟨13801644300408430,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨24039947405172232,[0, 6, 2, 1, 3, 11, 4, 5, 12]⟩,(.cut 3 8 true (.side 3 true) (.cut 0 2 true (.side 3 true) .terminal .terminal) .terminal)⟩,⟨⟨34216002332347272,[0, 9, 2, 7, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t29843 : CornerProof.Search := (.branch (2,3) (.branch (1,3) .done (.branch (1,1) .done .done)) .done)
def c29855 : Cut := ⟨29855,[(66026219018932111,68384298269608258),(311266461089251372,318340698841279812),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(10878787173485113,13598483966856391),(-10763603109415486,-8995002786374132),(5439393586742556,6799241983428195),(-1076360310941549,0)]⟩
def f29855 : AnnotatedLeaf := [⟨⟨32984177041692954,[2, 10, 1, 11, 5, 0]⟩,(.rotate 4 .terminal)⟩,⟨⟨11320848551347190,[0, 9, 6, 7, 8, 1, 11, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨27752568444887790,[0, 6, 7, 10, 1, 3, 5, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩]
def t29855 : CornerProof.Search := (.branch (2,0) (.branch (2,1) (.branch (1,3) .done .done) .done) .done)
def cuts : List Cut := [c29380,c29409,c29464,c29749,c29803,c29839,c29843,c29855]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f29380,t29380,c29380.box),(f29409,t29409,c29409.box),(f29464,t29464,c29464.box),(f29749,t29749,c29749.box),(f29803,t29803,c29803.box),(f29839,t29839,c29839.box),(f29843,t29843,c29843.box),(f29855,t29855,c29855.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check29380 : FifthStrict.CornerKernel.rawCheck f29380 t29380 c29380.box = true := check_of_batch batchCheckOK 0 rfl
theorem area29380 : StrictCut c29380 := physical c29380 f29380 t29380 check29380
theorem check29409 : FifthStrict.CornerKernel.rawCheck f29409 t29409 c29409.box = true := check_of_batch batchCheckOK 1 rfl
theorem area29409 : StrictCut c29409 := physical c29409 f29409 t29409 check29409
theorem check29464 : FifthStrict.CornerKernel.rawCheck f29464 t29464 c29464.box = true := check_of_batch batchCheckOK 2 rfl
theorem area29464 : StrictCut c29464 := physical c29464 f29464 t29464 check29464
theorem check29749 : FifthStrict.CornerKernel.rawCheck f29749 t29749 c29749.box = true := check_of_batch batchCheckOK 3 rfl
theorem area29749 : StrictCut c29749 := physical c29749 f29749 t29749 check29749
theorem check29803 : FifthStrict.CornerKernel.rawCheck f29803 t29803 c29803.box = true := check_of_batch batchCheckOK 4 rfl
theorem area29803 : StrictCut c29803 := physical c29803 f29803 t29803 check29803
theorem check29839 : FifthStrict.CornerKernel.rawCheck f29839 t29839 c29839.box = true := check_of_batch batchCheckOK 5 rfl
theorem area29839 : StrictCut c29839 := physical c29839 f29839 t29839 check29839
theorem check29843 : FifthStrict.CornerKernel.rawCheck f29843 t29843 c29843.box = true := check_of_batch batchCheckOK 6 rfl
theorem area29843 : StrictCut c29843 := physical c29843 f29843 t29843 check29843
theorem check29855 : FifthStrict.CornerKernel.rawCheck f29855 t29855 c29855.box = true := check_of_batch batchCheckOK 7 rfl
theorem area29855 : StrictCut c29855 := physical c29855 f29855 t29855 check29855
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area29380
  · exact area29409
  · exact area29464
  · exact area29749
  · exact area29803
  · exact area29839
  · exact area29843
  · exact area29855
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0501
