import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0043
def c9529 : Cut := ⟨9529,[(62489100142917890,63668139768255964),(84890853024341283,86659412462348393),(6189958033024885,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-9687242798473938),(4079545190056917,4419507289228326),(-2152720621883098,-1076360310941549)]⟩
def f9529 : AnnotatedLeaf := [⟨⟨13117766126633396,[0, 9, 2, 10, 1, 11, 7]⟩,(.rotate 5 .terminal)⟩,⟨⟨10316913894317002,[0, 2, 10, 1, 11, 7, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨48622914016977537,[0, 9, 5, 10, 1, 11, 7, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 7 true) .terminal .terminal))⟩]
def t9529 : CornerProof.Search := (.branch (1,3) .done .done)
def c9554 : Cut := ⟨9554,[(16506554754733027,18864634005409174),(141484755040568805,148558992792597245),(0,7074237752028440),(0,5439393586742556),(2152720621883097,3229080932824645),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f9554 : AnnotatedLeaf := [⟨⟨61640010053930699,[0, 2, 10, 1, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3413869606315962,[0, 2, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨7003714377681274,[0, 8, 3, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩]
def t9554 : CornerProof.Search := (.branch (2,3) .done .done)
def c9645 : Cut := ⟨9645,[(63668139768255964,66026219018932111),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-2152720621883098,-1614540466412324)]⟩
def f9645 : AnnotatedLeaf := [⟨⟨7804164359611745,[0, 2, 10, 3, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨44153896102587855,[0, 9, 8, 10, 11, 6, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨20099533575728335,[0, 8, 10, 3, 6, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩]
def t9645 : CornerProof.Search := (.branch (1,3) .done .done)
def c9647 : Cut := ⟨9647,[(63668139768255964,66026219018932111),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(9518938776799473,10878787173485113),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-1614540466412324)]⟩
def f9647 : AnnotatedLeaf := [⟨⟨28708296028078237,[0, 9, 8, 1, 11, 6, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨32394147884095635,[0, 2, 8, 10, 3, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10955150125754063,[0, 9, 2, 8, 10, 3, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t9647 : CornerProof.Search := (.branch (1,0) .done .done)
def c9769 : Cut := ⟨9769,[(70152857707615368,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f9769 : AnnotatedLeaf := [⟨⟨2789467132469787,[0, 6, 2, 10, 1, 12, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨37668524242955001,[0, 6, 2, 7, 10, 1, 11, 8, 12, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨31599602662503147,[0, 6, 2, 7, 10, 1, 5, 4]⟩,(.rotate 1 .terminal)⟩]
def t9769 : CornerProof.Search := (.branch (2,3) .done .done)
def c9813 : Cut := ⟨9813,[(73100456770960552,75458536021636699),(349290489006404238,350174768725407793),(3537118876014220,14148475504056880),(-18357953355256130,-17678029156913310),(-9149062643003164,-8610882487532389),(-16318180760227671,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,0),(-4305441243766195,-2152720621883098)]⟩
def f9813 : AnnotatedLeaf := [⟨⟨8067863520506779,[4, 0, 6, 2, 7, 10, 1, 11, 3, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨12732542855317480,[4, 9, 6, 2, 7, 1, 8, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨51257187662103676,[4, 0, 9, 6, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 5 true (.side 0 true) (.cut 3 5 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩]
def t9813 : CornerProof.Search := (.branch (1,0) .done .done)
def c9938 : Cut := ⟨9938,[(66026219018932111,70742377520284405),(344869090411386463,345753370130390018),(0,14148475504056880),(-5439393586742557,-4759469388399738),(-9149062643003164,-8610882487532389),(-5439393586742557,-1359848396685640),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f9938 : AnnotatedLeaf := [⟨⟨49246525992792968,[0, 6, 2, 7, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨14507693141599287,[0, 6, 2, 7, 1, 5, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8303374903535679,[0, 6, 2, 7, 1, 4]⟩,(.rotate 5 .terminal)⟩]
def t9938 : CornerProof.Search := (.branch (0,3) .done .done)
def c10069 : Cut := ⟨10069,[(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(0,679924198342819),(8610882487532388,9687242798473936),(-4759469388399738,-4079545190056918),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f10069 : AnnotatedLeaf := [⟨⟨23176746067473831,[0, 9, 8, 5, 1, 11, 4, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨19120074731981923,[0, 9, 8, 1, 11, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨29760773238472181,[0, 9, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t10069 : CornerProof.Search := (.branch (0,3) .done .done)
def cuts : List Cut := [c9529,c9554,c9645,c9647,c9769,c9813,c9938,c10069]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f9529,t9529,c9529.box),(f9554,t9554,c9554.box),(f9645,t9645,c9645.box),(f9647,t9647,c9647.box),(f9769,t9769,c9769.box),(f9813,t9813,c9813.box),(f9938,t9938,c9938.box),(f10069,t10069,c10069.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check9529 : FifthStrict.CornerKernel.rawCheck f9529 t9529 c9529.box = true := check_of_batch batchCheckOK 0 rfl
theorem area9529 : StrictCut c9529 := physical c9529 f9529 t9529 check9529
theorem check9554 : FifthStrict.CornerKernel.rawCheck f9554 t9554 c9554.box = true := check_of_batch batchCheckOK 1 rfl
theorem area9554 : StrictCut c9554 := physical c9554 f9554 t9554 check9554
theorem check9645 : FifthStrict.CornerKernel.rawCheck f9645 t9645 c9645.box = true := check_of_batch batchCheckOK 2 rfl
theorem area9645 : StrictCut c9645 := physical c9645 f9645 t9645 check9645
theorem check9647 : FifthStrict.CornerKernel.rawCheck f9647 t9647 c9647.box = true := check_of_batch batchCheckOK 3 rfl
theorem area9647 : StrictCut c9647 := physical c9647 f9647 t9647 check9647
theorem check9769 : FifthStrict.CornerKernel.rawCheck f9769 t9769 c9769.box = true := check_of_batch batchCheckOK 4 rfl
theorem area9769 : StrictCut c9769 := physical c9769 f9769 t9769 check9769
theorem check9813 : FifthStrict.CornerKernel.rawCheck f9813 t9813 c9813.box = true := check_of_batch batchCheckOK 5 rfl
theorem area9813 : StrictCut c9813 := physical c9813 f9813 t9813 check9813
theorem check9938 : FifthStrict.CornerKernel.rawCheck f9938 t9938 c9938.box = true := check_of_batch batchCheckOK 6 rfl
theorem area9938 : StrictCut c9938 := physical c9938 f9938 t9938 check9938
theorem check10069 : FifthStrict.CornerKernel.rawCheck f10069 t10069 c10069.box = true := check_of_batch batchCheckOK 7 rfl
theorem area10069 : StrictCut c10069 := physical c10069 f10069 t10069 check10069
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area9529
  · exact area9554
  · exact area9645
  · exact area9647
  · exact area9769
  · exact area9813
  · exact area9938
  · exact area10069
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0043
