import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0129
def c405 : Cut := ⟨405,[(66026219018932111,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-10330905183553073,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-11754864842950121),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f405 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩]
def t405 : CornerProof.Search := (.branch (2,1) (.branch (0,1) .done (.branch (0,0) .done (.branch (1,0) .done .done))) .done)
def c439 : Cut := ⟨439,[(66026219018932111,75458536021636699),(14148475504056880,28296951008113761),(219301370312881648,226375608064910089),(-21757574346970227,-10878787173485114),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-1760354051979652),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f439 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 6, 1, 9, 7, 10]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t439 : CornerProof.Search := (.branch (0,0) .done (.branch (1,0) (.branch (2,1) (.branch (0,1) .done .done) .done) .done))
def c442 : Cut := ⟨442,[(70742377520284405,75458536021636699),(14148475504056880,28296951008113761),(212227132560853208,226375608064910089),(-24477271140341506,-21757574346970227),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(-8610882487532389,-1393713484299629),(0,2719696793371278),(0,6949454144679586)]⟩
def f442 : AnnotatedLeaf := [⟨⟨72057594037927936,[4, 0, 5, 6, 12, 1, 7, 10]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩]
def t442 : CornerProof.Search := (.branch (2,3) .done (.branch (1,1) .done (.branch (1,0) (.branch (2,1) .done .done) .done)))
def c447 : Cut := ⟨447,[(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(221069929750888758,222838489188895868),(5439393586742556,10878787173485113),(-5381801554707744,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-1319146124261360),(0,10878787173485113),(2152720621883097,3229080932824645)]⟩
def f447 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 8, 2, 12, 9, 7, 10]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩]
def t447 : CornerProof.Search := (.branch (2,0) (.branch (1,1) (.branch (1,0) .done (.branch (0,3) .done .done)) .done) .done)
def c465 : Cut := ⟨465,[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-10316296226937823,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-10311524573060631),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f465 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t465 : CornerProof.Search := (.branch (1,0) (.branch (2,3) .done (.branch (2,1) .done (.branch (1,3) .done .done))) .done)
def c487 : Cut := ⟨487,[(64847179393594037,66026219018932111),(152096111668611465,155633230544625685),(7074237752028440,7958517471031995),(-21757574346970227,-20397725950284588),(-9687242798473938,-8610882487532389),(-19037877553598949,-16318180760227671),(-14260904024527511,-12916323731298583),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f487 : AnnotatedLeaf := [⟨⟨72057594037927936,[4, 8, 2, 5, 10, 1, 11]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩]
def t487 : CornerProof.Search := (.branch (1,1) .done (.branch (1,3) .done (.branch (2,1) (.branch (0,1) .done .done) .done)))
def c508 : Cut := ⟨508,[(9432317002704587,18864634005409174),(141484755040568805,143253314478575915),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]⟩
def f508 : AnnotatedLeaf := [⟨⟨72057594037927936,[9, 2, 10, 1, 4, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t508 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) .done (.branch (1,1) (.branch (1,0) .done .done) .done)))
def c531 : Cut := ⟨531,[(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(14148475504056880,21222713256085320),(-10878787173485114,-8159090380113836),(4305441243766194,6132994046217798),(-10878787173485114,-5492585061509474),(3146779631218285,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f531 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 8, 1, 4]⟩,.terminal⟩]
def t531 : CornerProof.Search := (.branch (0,1) (.branch (1,3) (.branch (1,1) .done (.branch (2,1) .done .done)) .done) .done)
def cuts : List Cut := [c405,c439,c442,c447,c465,c487,c508,c531]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f405,t405,c405.box),(f439,t439,c439.box),(f442,t442,c442.box),(f447,t447,c447.box),(f465,t465,c465.box),(f487,t487,c487.box),(f508,t508,c508.box),(f531,t531,c531.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check405 : FifthStrict.CornerKernel.rawCheck f405 t405 c405.box = true := check_of_batch batchCheckOK 0 rfl
theorem area405 : StrictCut c405 := physical c405 f405 t405 check405
theorem check439 : FifthStrict.CornerKernel.rawCheck f439 t439 c439.box = true := check_of_batch batchCheckOK 1 rfl
theorem area439 : StrictCut c439 := physical c439 f439 t439 check439
theorem check442 : FifthStrict.CornerKernel.rawCheck f442 t442 c442.box = true := check_of_batch batchCheckOK 2 rfl
theorem area442 : StrictCut c442 := physical c442 f442 t442 check442
theorem check447 : FifthStrict.CornerKernel.rawCheck f447 t447 c447.box = true := check_of_batch batchCheckOK 3 rfl
theorem area447 : StrictCut c447 := physical c447 f447 t447 check447
theorem check465 : FifthStrict.CornerKernel.rawCheck f465 t465 c465.box = true := check_of_batch batchCheckOK 4 rfl
theorem area465 : StrictCut c465 := physical c465 f465 t465 check465
theorem check487 : FifthStrict.CornerKernel.rawCheck f487 t487 c487.box = true := check_of_batch batchCheckOK 5 rfl
theorem area487 : StrictCut c487 := physical c487 f487 t487 check487
theorem check508 : FifthStrict.CornerKernel.rawCheck f508 t508 c508.box = true := check_of_batch batchCheckOK 6 rfl
theorem area508 : StrictCut c508 := physical c508 f508 t508 check508
theorem check531 : FifthStrict.CornerKernel.rawCheck f531 t531 c531.box = true := check_of_batch batchCheckOK 7 rfl
theorem area531 : StrictCut c531 := physical c531 f531 t531 check531
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area405
  · exact area439
  · exact area442
  · exact area447
  · exact area465
  · exact area487
  · exact area508
  · exact area531
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0129
