import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0332
def c16845 : Cut := ⟨16845,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-16318180760227671,-13598483966856393),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f16845 : AnnotatedLeaf := [⟨⟨3371848211546428,[0, 6, 2, 1, 8, 5]⟩,(.rotate 3 .terminal)⟩,⟨⟨12473231857784168,[0, 6, 2, 7, 1, 3, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨27796528765397697,[2, 7, 1, 8, 4, 0, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨28415985203199641,[0, 6, 2, 7, 1, 8, 5]⟩,(.rotate 5 .terminal)⟩]
def t16845 : CornerProof.Search := (.branch (1,1) (.branch (1,3) .done .done) .done)
def c17006 : Cut := ⟨17006,[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(10878787173485113,16318180760227669),(-10225422953944712,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f17006 : AnnotatedLeaf := [⟨⟨25728998378181128,[2, 7, 1, 3, 5, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨10777126446318959,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨12305787014832216,[0, 9, 6, 2, 7, 10, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨23245682198595630,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t17006 : CornerProof.Search := (.branch (2,3) (.branch (2,1) .done .done) .done)
def c17037 : Cut := ⟨17037,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f17037 : AnnotatedLeaf := [⟨⟨2288321052301867,[0, 5, 3, 4, 10]⟩,.terminal⟩,⟨⟨10073118204133662,[0, 5, 12, 3, 7, 10]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨6828861797889441,[0, 2, 12, 1, 7, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨52867292983602964,[0, 5, 1, 7, 10]⟩,.terminal⟩]
def t17037 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) .done .done))
def c17052 : Cut := ⟨17052,[(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(2719696793371278,3399620991714097),(-3229080932824647,-2152720621883098)]⟩
def f17052 : AnnotatedLeaf := [⟨⟨37373507304092540,[0, 9, 2, 10, 1, 7, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨6663102237946848,[0, 8, 5, 10, 1, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨9011877377861122,[0, 9, 2, 10, 1, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨19009107118027424,[0, 9, 8, 5, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t17052 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) .done .done))
def c17061 : Cut := ⟨17061,[(61310060517579817,63668139768255964),(84890853024341283,99039328528398163),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(5439393586742556,9518938776799473),(-12710521478118738,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647)]⟩
def f17061 : AnnotatedLeaf := [⟨⟨5148500831754832,[0, 9, 8, 5, 3, 4]⟩,(.rotate 4 .terminal)⟩,⟨⟨18227498413725518,[0, 9, 8, 5, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨15331218862775683,[0, 9, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨33350375929671901,[0, 9, 2, 10, 1, 7, 12]⟩,(.rotate 1 .terminal)⟩]
def t17061 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) .done .done))
def c17112 : Cut := ⟨17112,[(66026219018932111,68384298269608258),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6996342021120067,-6458161865649292),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f17112 : AnnotatedLeaf := [⟨⟨26542885227902228,[0, 2, 10, 11, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨8249371627914330,[0, 9, 5, 1, 3, 7, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨22734206803648094,[0, 9, 5, 10, 1, 3, 7, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 7 true) .terminal .terminal))⟩,⟨⟨14531130378463281,[0, 9, 8, 5, 10, 11, 7, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 7 true) .terminal .terminal))⟩]
def t17112 : CornerProof.Search := (.branch (2,0) (.branch (1,3) .done .done) .done)
def c17191 : Cut := ⟨17191,[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f17191 : AnnotatedLeaf := [⟨⟨23429751400440230,[4, 0, 8, 1, 11, 6]⟩,(.rotate 2 .terminal)⟩,⟨⟨16636398281062633,[4, 0, 7, 8, 10, 1, 11, 6]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12606635480940139,[4, 9, 2, 1, 6]⟩,.terminal⟩,⟨⟨19384808875484932,[8, 10, 1, 6, 4, 9]⟩,(.rotate 5 .terminal)⟩]
def t17191 : CornerProof.Search := (.branch (1,3) (.branch (1,1) .done .done) .done)
def c17197 : Cut := ⟨17197,[(57772941641565597,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-8072702332061615,-7534522176590841),(-19037877553598949,-16318180760227671),(-12596382249162660,-8894902538464463),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f17197 : AnnotatedLeaf := [⟨⟨23386350390931844,[4, 9, 2, 1, 11, 6]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8818615532763095,[8, 5, 10, 1, 4, 0]⟩,(.rotate 4 .terminal)⟩,⟨⟨8443093505954405,[4, 0, 8, 10, 1, 11, 6]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨31409534608278590,[8, 5, 10, 1, 6, 4, 0]⟩,(.rotate 6 .terminal)⟩]
def t17197 : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) .done .done))
def cuts : List Cut := [c16845,c17006,c17037,c17052,c17061,c17112,c17191,c17197]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f16845,t16845,c16845.box),(f17006,t17006,c17006.box),(f17037,t17037,c17037.box),(f17052,t17052,c17052.box),(f17061,t17061,c17061.box),(f17112,t17112,c17112.box),(f17191,t17191,c17191.box),(f17197,t17197,c17197.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check16845 : FifthStrict.CornerKernel.rawCheck f16845 t16845 c16845.box = true := check_of_batch batchCheckOK 0 rfl
theorem area16845 : StrictCut c16845 := physical c16845 f16845 t16845 check16845
theorem check17006 : FifthStrict.CornerKernel.rawCheck f17006 t17006 c17006.box = true := check_of_batch batchCheckOK 1 rfl
theorem area17006 : StrictCut c17006 := physical c17006 f17006 t17006 check17006
theorem check17037 : FifthStrict.CornerKernel.rawCheck f17037 t17037 c17037.box = true := check_of_batch batchCheckOK 2 rfl
theorem area17037 : StrictCut c17037 := physical c17037 f17037 t17037 check17037
theorem check17052 : FifthStrict.CornerKernel.rawCheck f17052 t17052 c17052.box = true := check_of_batch batchCheckOK 3 rfl
theorem area17052 : StrictCut c17052 := physical c17052 f17052 t17052 check17052
theorem check17061 : FifthStrict.CornerKernel.rawCheck f17061 t17061 c17061.box = true := check_of_batch batchCheckOK 4 rfl
theorem area17061 : StrictCut c17061 := physical c17061 f17061 t17061 check17061
theorem check17112 : FifthStrict.CornerKernel.rawCheck f17112 t17112 c17112.box = true := check_of_batch batchCheckOK 5 rfl
theorem area17112 : StrictCut c17112 := physical c17112 f17112 t17112 check17112
theorem check17191 : FifthStrict.CornerKernel.rawCheck f17191 t17191 c17191.box = true := check_of_batch batchCheckOK 6 rfl
theorem area17191 : StrictCut c17191 := physical c17191 f17191 t17191 check17191
theorem check17197 : FifthStrict.CornerKernel.rawCheck f17197 t17197 c17197.box = true := check_of_batch batchCheckOK 7 rfl
theorem area17197 : StrictCut c17197 := physical c17197 f17197 t17197 check17197
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area16845
  · exact area17006
  · exact area17037
  · exact area17052
  · exact area17061
  · exact area17112
  · exact area17191
  · exact area17197
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0332
