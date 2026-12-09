import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0062
def c26406 : Cut := ⟨26406,[(56593902016227524,58951981266903670),(212227132560853208,226375608064910089),(0,14148475504056880),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f26406 : AnnotatedLeaf := [⟨⟨23553590975722351,[8, 1, 4, 0, 7]⟩,.terminal⟩,⟨⟨40761693381403870,[0, 2, 1, 5, 4]⟩,.terminal⟩,⟨⟨7742309680801714,[0, 7, 2, 1, 5, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩]
def t26406 : CornerProof.Search := (.branch (1,3) .done .done)
def c26415 : Cut := ⟨26415,[(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(0,2719696793371278),(7534522176590839,8610882487532388),(-5439393586742557,-4079545190056918),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]⟩
def f26415 : AnnotatedLeaf := [⟨⟨37355296871571978,[0, 9, 2, 3, 10, 1, 11, 4, 7]⟩,(.cut 2 7 true (.side 3 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨23497822505275623,[0, 9, 8, 10, 1, 4, 7, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨11204474661080334,[7, 0, 9, 8, 5, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t26415 : CornerProof.Search := (.branch (0,0) .done .done)
def c26467 : Cut := ⟨26467,[(16506554754733027,18864634005409174),(159170349420639905,162707468296654125),(14148475504056880,21222713256085320),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(0,5439393586742556),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]⟩
def f26467 : AnnotatedLeaf := [⟨⟨4153817510276398,[0, 9, 8, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨59157524194001300,[4, 0, 9, 8, 3, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨8746252333650237,[0, 9, 2, 3, 11, 6, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩]
def t26467 : CornerProof.Search := (.branch (2,3) .done .done)
def c26537 : Cut := ⟨26537,[(4716158501352293,5895198126690366),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(20397725950284586,21757574346970226),(8610882487532388,12245904199825344),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(2152720621883097,4305441243766194)]⟩
def f26537 : AnnotatedLeaf := [⟨⟨18473116000205928,[0, 9, 8, 5, 1, 3, 11, 4, 7]⟩,(.cut 2 7 true (.side 5 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) .terminal)⟩,⟨⟨24586509660269469,[0, 9, 8, 1, 3, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) .terminal)⟩,⟨⟨28997968377452538,[0, 2, 5, 3, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t26537 : CornerProof.Search := (.branch (1,0) .done .done)
def c26541 : Cut := ⟨26541,[(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(20397725950284586,21757574346970226),(8610882487532388,12370149506345241),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(5439393586742556,8159090380113834),(2152720621883097,4305441243766194)]⟩
def f26541 : AnnotatedLeaf := [⟨⟨1574121198614506,[0, 9, 2, 3, 11, 4, 7]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨36279652742133216,[0, 8, 1, 11, 4, 7]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨34203820097180212,[0, 2, 10, 11, 4, 7]⟩,(.rotate 3 .terminal)⟩]
def t26541 : CornerProof.Search := (.branch (1,0) .done .done)
def c26545 : Cut := ⟨26545,[(9432317002704587,14148475504056880),(141484755040568805,162707468296654125),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,14657581800282244),(0,1359848396685639),(2152720621883097,4305441243766194)]⟩
def f26545 : AnnotatedLeaf := [⟨⟨62513297004836213,[4, 0, 9, 2, 1, 11]⟩,.terminal⟩,⟨⟨289949670345456,[0, 9, 8, 1, 11, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨9254347362746265,[0, 9, 2, 1, 11, 4, 12]⟩,(.rotate 3 .terminal)⟩]
def t26545 : CornerProof.Search := (.branch (2,3) .done .done)
def c26649 : Cut := ⟨26649,[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-2719696793371279,0),(0,2152720621883097)]⟩
def f26649 : AnnotatedLeaf := [⟨⟨34576043433219738,[2, 7, 10, 1, 11, 4, 0, 6]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11826359883351395,[5, 0, 6, 2, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨25655190721356801,[5, 0, 6, 2, 10, 1]⟩,.terminal⟩]
def t26649 : CornerProof.Search := (.branch (2,0) .done .done)
def c26651 : Cut := ⟨26651,[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-8159090380113836,-5439393586742557),(-2152720621883098,0),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-2719696793371279,0),(0,2152720621883097)]⟩
def f26651 : AnnotatedLeaf := [⟨⟨19017517464230749,[5, 0, 6, 2, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨23592320514919447,[0, 6, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨29447756058777738,[4, 0, 6, 2, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t26651 : CornerProof.Search := (.branch (1,0) .done .done)
def cuts : List Cut := [c26406,c26415,c26467,c26537,c26541,c26545,c26649,c26651]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f26406,t26406,c26406.box),(f26415,t26415,c26415.box),(f26467,t26467,c26467.box),(f26537,t26537,c26537.box),(f26541,t26541,c26541.box),(f26545,t26545,c26545.box),(f26649,t26649,c26649.box),(f26651,t26651,c26651.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check26406 : FifthStrict.CornerKernel.rawCheck f26406 t26406 c26406.box = true := check_of_batch batchCheckOK 0 rfl
theorem area26406 : StrictCut c26406 := physical c26406 f26406 t26406 check26406
theorem check26415 : FifthStrict.CornerKernel.rawCheck f26415 t26415 c26415.box = true := check_of_batch batchCheckOK 1 rfl
theorem area26415 : StrictCut c26415 := physical c26415 f26415 t26415 check26415
theorem check26467 : FifthStrict.CornerKernel.rawCheck f26467 t26467 c26467.box = true := check_of_batch batchCheckOK 2 rfl
theorem area26467 : StrictCut c26467 := physical c26467 f26467 t26467 check26467
theorem check26537 : FifthStrict.CornerKernel.rawCheck f26537 t26537 c26537.box = true := check_of_batch batchCheckOK 3 rfl
theorem area26537 : StrictCut c26537 := physical c26537 f26537 t26537 check26537
theorem check26541 : FifthStrict.CornerKernel.rawCheck f26541 t26541 c26541.box = true := check_of_batch batchCheckOK 4 rfl
theorem area26541 : StrictCut c26541 := physical c26541 f26541 t26541 check26541
theorem check26545 : FifthStrict.CornerKernel.rawCheck f26545 t26545 c26545.box = true := check_of_batch batchCheckOK 5 rfl
theorem area26545 : StrictCut c26545 := physical c26545 f26545 t26545 check26545
theorem check26649 : FifthStrict.CornerKernel.rawCheck f26649 t26649 c26649.box = true := check_of_batch batchCheckOK 6 rfl
theorem area26649 : StrictCut c26649 := physical c26649 f26649 t26649 check26649
theorem check26651 : FifthStrict.CornerKernel.rawCheck f26651 t26651 c26651.box = true := check_of_batch batchCheckOK 7 rfl
theorem area26651 : StrictCut c26651 := physical c26651 f26651 t26651 check26651
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area26406
  · exact area26415
  · exact area26467
  · exact area26537
  · exact area26541
  · exact area26545
  · exact area26649
  · exact area26651
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0062
