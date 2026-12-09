import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0360
def c32209 : Cut := ⟨32209,[(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(0,14148475504056880),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-13992684042240132,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-43135837518924)]⟩
def f32209 : AnnotatedLeaf := [⟨⟨9533657152871270,[0, 9, 2, 5, 10, 1, 7, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6164213863525858,[0, 2, 5, 10, 1, 3, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨30551901057404371,[0, 9, 5, 1, 3, 7, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨25807821964126436,[0, 8, 2, 5, 11, 7, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t32209 : CornerProof.Search := (.branch (0,0) .done (.branch (1,0) .done .done))
def c32288 : Cut := ⟨32288,[(66026219018932111,70742377520284405),(86659412462348393,88427971900355503),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-1614540466412324,-1076360310941549)]⟩
def f32288 : AnnotatedLeaf := [⟨⟨10160578479345746,[2, 10, 1, 3, 7, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨28708406982132164,[0, 9, 8, 5, 1, 3, 7, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨24427066333159337,[0, 9, 2, 10, 11, 7, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨8761542243290687,[0, 9, 8, 5, 10, 11, 7, 12]⟩,(.rotate 4 .terminal)⟩]
def t32288 : CornerProof.Search := (.branch (0,3) (.branch (2,1) .done .done) .done)
def c32331 : Cut := ⟨32331,[(0,9432317002704587),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(2152720621883097,3229080932824645)]⟩
def f32331 : AnnotatedLeaf := [⟨⟨8846210339869274,[4, 12, 2, 10, 1, 6]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨30718804171364346,[2, 8, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨10905778435002246,[2, 3, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 3 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨21586801091692068,[2, 8, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩]
def t32331 : CornerProof.Search := (.branch (0,0) .done (.branch (2,0) .done .done))
def c32345 : Cut := ⟨32345,[(2358079250676146,3537118876014219),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,-4759469388399738),(0,4305441243766194)]⟩
def f32345 : AnnotatedLeaf := [⟨⟨18184658066172245,[4, 7, 0, 2, 3, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨20096749846755461,[2, 8, 5, 10, 1, 6, 4, 7, 12, 0]⟩,(.cut 0 5 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩,⟨⟨28045964702013675,[4, 7, 0, 2, 8, 5, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨5730221422986553,[9, 10, 1, 6, 4, 7]⟩,(.rotate 3 .terminal)⟩]
def t32345 : CornerProof.Search := (.branch (0,0) .done (.branch (2,3) .done .done))
def c32433 : Cut := ⟨32433,[(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(4305441243766194,5381801554707742),(-8159090380113836,-2719696793371279),(4305441243766194,6458161865649291),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]⟩
def f32433 : AnnotatedLeaf := [⟨⟨26939466761650794,[9, 8, 1, 11, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨17955379034464657,[4, 12, 9, 2, 5, 1, 11, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨25767719128565880,[2, 1, 11, 6, 4, 7, 12, 0]⟩,.terminal⟩,⟨⟨1395029113246602,[2, 1, 11, 4, 7, 12, 9]⟩,.terminal⟩]
def t32433 : CornerProof.Search := (.branch (2,1) (.branch (2,3) .done .done) .done)
def c32470 : Cut := ⟨32470,[(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-8159090380113836,-6799241983428197),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]⟩
def f32470 : AnnotatedLeaf := [⟨⟨26939466761650794,[9, 8, 1, 11, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨17955379034464657,[4, 12, 9, 2, 5, 1, 11, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨25767719128565880,[2, 1, 11, 6, 4, 7, 12, 0]⟩,.terminal⟩,⟨⟨1395029113246602,[2, 1, 11, 4, 7, 12, 9]⟩,.terminal⟩]
def t32470 : CornerProof.Search := (.branch (2,1) (.branch (2,3) .done .done) .done)
def c32481 : Cut := ⟨32481,[(0,2358079250676146),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-5154044793776422,-4079545190056918),(10763603109415485,11032693187150872),(0,1239325765617727),(11839963420357033,12785277629053386),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f32481 : AnnotatedLeaf := [⟨⟨13854354156071152,[0, 9, 1, 11, 6, 4, 12]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨13222011009576715,[4, 12, 0, 5, 1, 11, 6]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨26908706599704341,[0, 10, 1, 11, 6, 4, 12]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨18072522272575726,[0, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩]
def t32481 : CornerProof.Search := (.branch (1,1) (.branch (1,0) .done .done) .done)
def c32508 : Cut := ⟨32508,[(4716158501352293,9432317002704587),(113187804032455044,141484755040568805),(7074237752028440,10611356628042660),(0,5439393586742556),(6458161865649291,8610882487532388),(-5439393586742557,0),(3753947727220972,8610882487532388),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f32508 : AnnotatedLeaf := [⟨⟨331489936559599,[0, 9, 5, 10, 1, 4]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨21308593854813438,[4, 0, 9, 2, 10, 1, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨26055559503250940,[9, 2, 10, 1, 4, 7, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨24361950743303957,[0, 9, 8, 5, 10, 1, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩]
def t32508 : CornerProof.Search := (.branch (2,1) .done (.branch (1,3) .done .done))
def cuts : List Cut := [c32209,c32288,c32331,c32345,c32433,c32470,c32481,c32508]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f32209,t32209,c32209.box),(f32288,t32288,c32288.box),(f32331,t32331,c32331.box),(f32345,t32345,c32345.box),(f32433,t32433,c32433.box),(f32470,t32470,c32470.box),(f32481,t32481,c32481.box),(f32508,t32508,c32508.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check32209 : FifthStrict.CornerKernel.rawCheck f32209 t32209 c32209.box = true := check_of_batch batchCheckOK 0 rfl
theorem area32209 : StrictCut c32209 := physical c32209 f32209 t32209 check32209
theorem check32288 : FifthStrict.CornerKernel.rawCheck f32288 t32288 c32288.box = true := check_of_batch batchCheckOK 1 rfl
theorem area32288 : StrictCut c32288 := physical c32288 f32288 t32288 check32288
theorem check32331 : FifthStrict.CornerKernel.rawCheck f32331 t32331 c32331.box = true := check_of_batch batchCheckOK 2 rfl
theorem area32331 : StrictCut c32331 := physical c32331 f32331 t32331 check32331
theorem check32345 : FifthStrict.CornerKernel.rawCheck f32345 t32345 c32345.box = true := check_of_batch batchCheckOK 3 rfl
theorem area32345 : StrictCut c32345 := physical c32345 f32345 t32345 check32345
theorem check32433 : FifthStrict.CornerKernel.rawCheck f32433 t32433 c32433.box = true := check_of_batch batchCheckOK 4 rfl
theorem area32433 : StrictCut c32433 := physical c32433 f32433 t32433 check32433
theorem check32470 : FifthStrict.CornerKernel.rawCheck f32470 t32470 c32470.box = true := check_of_batch batchCheckOK 5 rfl
theorem area32470 : StrictCut c32470 := physical c32470 f32470 t32470 check32470
theorem check32481 : FifthStrict.CornerKernel.rawCheck f32481 t32481 c32481.box = true := check_of_batch batchCheckOK 6 rfl
theorem area32481 : StrictCut c32481 := physical c32481 f32481 t32481 check32481
theorem check32508 : FifthStrict.CornerKernel.rawCheck f32508 t32508 c32508.box = true := check_of_batch batchCheckOK 7 rfl
theorem area32508 : StrictCut c32508 := physical c32508 f32508 t32508 check32508
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area32209
  · exact area32288
  · exact area32331
  · exact area32345
  · exact area32433
  · exact area32470
  · exact area32481
  · exact area32508
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0360
