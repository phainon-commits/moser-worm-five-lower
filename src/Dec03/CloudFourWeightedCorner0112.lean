import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0112
def c19661 : Cut := ⟨19661,[(70742377520284405,71921417145622478),(344869090411386463,346637649849393573),(5305678314021330,7074237752028440),(-13598483966856393,-12918559768513574),(-8610882487532389,-7534522176590841),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f19661 : AnnotatedLeaf := [⟨⟨4650671482644916,[0, 9, 6, 2, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12062743451498531,[0, 9, 6, 2, 1, 11, 5, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨25870785745681589,[2, 10, 1, 11, 8, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨29473393358102898,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t19661 : CornerProof.Search := (.branch (2,3) .done .done)
def c19690 : Cut := ⟨19690,[(73100456770960552,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,12379916066049770),(-16318180760227671,-15638256561884852),(-8610882487532389,-8072702332061615),(-15638256561884852,-14958332363542032),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-4305441243766195,-1076360310941549)]⟩
def f19690 : AnnotatedLeaf := [⟨⟨8342270944279007,[0, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨10609506215183119,[6, 2, 7, 10, 1, 11, 3, 5, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨25056034709235192,[0, 9, 6, 2, 7, 1, 11, 3, 8, 5, 4]⟩,(.cut 3 8 true (.side 7 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨28049782169230616,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t19690 : CornerProof.Search := (.branch (0,3) .done .done)
def c19701 : Cut := ⟨19701,[(68384298269608258,70742377520284405),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-8072702332061615,-7534522176590841),(-10878787173485114,-8159090380113836),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f19701 : AnnotatedLeaf := [⟨⟨15978969852466906,[0, 6, 2, 10, 1, 8, 4]⟩,.terminal⟩,⟨⟨13657121122235131,[0, 9, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨25804564312357575,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨16616938750868322,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t19701 : CornerProof.Search := (.branch (1,0) .done .done)
def c19737 : Cut := ⟨19737,[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-7534522176590841,-6458161865649292),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f19737 : AnnotatedLeaf := [⟨⟨8262825357181964,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨6665213741624942,[0, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨34737211987673392,[0, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨22392342951447636,[0, 9, 6, 2, 1, 3, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t19737 : CornerProof.Search := (.branch (0,0) .done .done)
def c19888 : Cut := ⟨19888,[(0,9432317002704587),(380240279171528664,382008838609535774),(3537118876014220,7074237752028440),(19037877553598947,21757574346970226),(8610882487532388,9687242798473936),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]⟩
def f19888 : AnnotatedLeaf := [⟨⟨4860491523153128,[0, 6, 1, 3, 8, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨35878050586681583,[0, 9, 6, 10, 3, 8, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14000862651221029,[0, 6, 3, 11, 8, 5, 12]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨17318189276872194,[0, 9, 6, 3, 11, 4, 12]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩]
def t19888 : CornerProof.Search := (.branch (0,0) .done .done)
def c19951 : Cut := ⟨19951,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]⟩
def f19951 : AnnotatedLeaf := [⟨⟨8136794455345012,[0, 5, 1, 3, 7]⟩,.terminal⟩,⟨⟨20049864111992939,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨29919185776207480,[5, 1, 7, 0, 8]⟩,.terminal⟩,⟨⟨13951749694382503,[0, 2, 1, 3, 7]⟩,.terminal⟩]
def t19951 : CornerProof.Search := (.branch (1,0) .done .done)
def c19952 : Cut := ⟨19952,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(5439393586742556,10878787173485113),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]⟩
def f19952 : AnnotatedLeaf := [⟨⟨8136794455345012,[0, 5, 1, 3, 7]⟩,.terminal⟩,⟨⟨20049864111992939,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨29919185776207480,[5, 1, 7, 0, 8]⟩,.terminal⟩,⟨⟨13951749694382503,[0, 2, 1, 3, 7]⟩,.terminal⟩]
def t19952 : CornerProof.Search := (.branch (1,0) .done .done)
def c20012 : Cut := ⟨20012,[(61310060517579817,66026219018932111),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-2152720621883098,-1614540466412324)]⟩
def f20012 : AnnotatedLeaf := [⟨⟨15499745491055707,[0, 9, 5, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨22529424453654262,[0, 8, 5, 10, 1, 3, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8049170843864618,[5, 1, 4, 12, 0, 9, 2]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨25979253249353347,[0, 9, 8, 5, 10, 1, 11, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t20012 : CornerProof.Search := (.branch (1,1) .done .done)
def cuts : List Cut := [c19661,c19690,c19701,c19737,c19888,c19951,c19952,c20012]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f19661,t19661,c19661.box),(f19690,t19690,c19690.box),(f19701,t19701,c19701.box),(f19737,t19737,c19737.box),(f19888,t19888,c19888.box),(f19951,t19951,c19951.box),(f19952,t19952,c19952.box),(f20012,t20012,c20012.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check19661 : FifthStrict.CornerKernel.rawCheck f19661 t19661 c19661.box = true := check_of_batch batchCheckOK 0 rfl
theorem area19661 : StrictCut c19661 := physical c19661 f19661 t19661 check19661
theorem check19690 : FifthStrict.CornerKernel.rawCheck f19690 t19690 c19690.box = true := check_of_batch batchCheckOK 1 rfl
theorem area19690 : StrictCut c19690 := physical c19690 f19690 t19690 check19690
theorem check19701 : FifthStrict.CornerKernel.rawCheck f19701 t19701 c19701.box = true := check_of_batch batchCheckOK 2 rfl
theorem area19701 : StrictCut c19701 := physical c19701 f19701 t19701 check19701
theorem check19737 : FifthStrict.CornerKernel.rawCheck f19737 t19737 c19737.box = true := check_of_batch batchCheckOK 3 rfl
theorem area19737 : StrictCut c19737 := physical c19737 f19737 t19737 check19737
theorem check19888 : FifthStrict.CornerKernel.rawCheck f19888 t19888 c19888.box = true := check_of_batch batchCheckOK 4 rfl
theorem area19888 : StrictCut c19888 := physical c19888 f19888 t19888 check19888
theorem check19951 : FifthStrict.CornerKernel.rawCheck f19951 t19951 c19951.box = true := check_of_batch batchCheckOK 5 rfl
theorem area19951 : StrictCut c19951 := physical c19951 f19951 t19951 check19951
theorem check19952 : FifthStrict.CornerKernel.rawCheck f19952 t19952 c19952.box = true := check_of_batch batchCheckOK 6 rfl
theorem area19952 : StrictCut c19952 := physical c19952 f19952 t19952 check19952
theorem check20012 : FifthStrict.CornerKernel.rawCheck f20012 t20012 c20012.box = true := check_of_batch batchCheckOK 7 rfl
theorem area20012 : StrictCut c20012 := physical c20012 f20012 t20012 check20012
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area19661
  · exact area19690
  · exact area19701
  · exact area19737
  · exact area19888
  · exact area19951
  · exact area19952
  · exact area20012
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0112
