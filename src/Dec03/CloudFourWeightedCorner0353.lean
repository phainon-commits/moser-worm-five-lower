import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0353
def c29300 : Cut := ⟨29300,[(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(0,2719696793371278),(4305441243766194,6458161865649291),(-2719696793371279,0),(4305441243766194,8610882487532388),(0,679924198342819),(0,2152720621883097)]⟩
def f29300 : AnnotatedLeaf := [⟨⟨22240526608008977,[0, 9, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩,⟨⟨19647294278881182,[0, 9, 8, 5, 10, 1, 11, 4, 7]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨26435646522381599,[0, 8, 3, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨3734126628656177,[0, 2, 3, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩]
def t29300 : CornerProof.Search := (.branch (2,3) (.branch (1,3) .done .done) .done)
def c29303 : Cut := ⟨29303,[(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,12916323731298582),(1359848396685639,2719696793371278),(0,4305441243766194)]⟩
def f29303 : AnnotatedLeaf := [⟨⟨4843812856264327,[0, 8, 5, 10, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9850295082550930,[0, 9, 8, 5, 10, 1, 11, 4, 7]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨37690055305894841,[0, 9, 2, 10, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨19673430793217837,[0, 8, 3, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩]
def t29303 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) .done .done))
def c29304 : Cut := ⟨29304,[(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(0,7074237752028440),(2719696793371278,4079545190056917),(2152720621883097,4305441243766194),(-2719696793371279,0),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]⟩
def f29304 : AnnotatedLeaf := [⟨⟨35610423097542807,[0, 8, 10, 1, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1834670725482934,[0, 8, 3, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨5353122277345799,[0, 9, 2, 10, 1, 6, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨29259377937556394,[0, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩]
def t29304 : CornerProof.Search := (.branch (2,3) .done (.branch (1,3) .done .done))
def c29451 : Cut := ⟨29451,[(9432317002704587,11790396253380733),(127336279536511924,137947636164554584),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(10878787173485113,12238635570170752),(6458161865649291,8610882487532388),(1359848396685639,2719696793371278),(1076360310941548,2152720621883097)]⟩
def f29451 : AnnotatedLeaf := [⟨⟨11117904174404483,[0, 2, 3, 11, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩,⟨⟨18321234732875041,[0, 9, 8, 3, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20132152463282236,[0, 9, 2, 5, 3, 11, 6, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 5 true) .terminal .terminal) .terminal)⟩,⟨⟨22486302667366174,[0, 9, 8, 10, 3, 6, 4, 7]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩]
def t29451 : CornerProof.Search := (.branch (1,0) (.branch (0,3) .done .done) .done)
def c29638 : Cut := ⟨29638,[(61310060517579817,62489100142917890),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-1359848396685640,-679924198342820),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(0,679924198342819),(-1076360310941549,0)]⟩
def f29638 : AnnotatedLeaf := [⟨⟨5526234156485335,[0, 2, 7, 10, 1, 11, 8, 4]⟩,.terminal⟩,⟨⟨27813225446685007,[0, 6, 2, 7, 10, 1, 11, 3, 8, 4]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 3 true) .terminal .terminal))⟩,⟨⟨4989579964683502,[2, 7, 10, 1, 11, 3, 5, 0]⟩,(.rotate 7 .terminal)⟩,⟨⟨33728554470074089,[0, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t29638 : CornerProof.Search := (.branch (2,0) (.branch (2,3) .done .done) .done)
def c29644 : Cut := ⟨29644,[(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-1359848396685640,-679924198342820),(-3767261088295421,-3229080932824647),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-1614540466412324,-1076360310941549)]⟩
def f29644 : AnnotatedLeaf := [⟨⟨5526234156485335,[0, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨27813225446685007,[0, 6, 2, 7, 10, 1, 11, 3, 8, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨4989579964683502,[2, 7, 10, 1, 11, 3, 5, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨33728554470074089,[0, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t29644 : CornerProof.Search := (.branch (2,0) (.branch (1,3) .done .done) .done)
def c29666 : Cut := ⟨29666,[(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-7534522176590841,-6458161865649292),(-4079545190056918,0),(-8610882487532389,-5078245248880104),(-1359848396685640,0),(-1614540466412324,-1076360310941549)]⟩
def f29666 : AnnotatedLeaf := [⟨⟨25834382969749568,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5333710100274047,[0, 9, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨32731898360934586,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8157602606969733,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t29666 : CornerProof.Search := (.branch (2,3) .done (.branch (1,0) .done .done))
def c29695 : Cut := ⟨29695,[(66026219018932111,68384298269608258),(336026293221350912,339563412097365133),(3537118876014220,10611356628042660),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195),(-4079545190056918,-2719696793371279),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f29695 : AnnotatedLeaf := [⟨⟨14642651106509615,[0, 9, 6, 2, 1, 11, 5]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨35410372590023834,[0, 9, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13156830218803786,[0, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨8847740122590699,[0, 6, 2, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t29695 : CornerProof.Search := (.branch (0,3) (.branch (1,0) .done .done) .done)
def cuts : List Cut := [c29300,c29303,c29304,c29451,c29638,c29644,c29666,c29695]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f29300,t29300,c29300.box),(f29303,t29303,c29303.box),(f29304,t29304,c29304.box),(f29451,t29451,c29451.box),(f29638,t29638,c29638.box),(f29644,t29644,c29644.box),(f29666,t29666,c29666.box),(f29695,t29695,c29695.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check29300 : FifthStrict.CornerKernel.rawCheck f29300 t29300 c29300.box = true := check_of_batch batchCheckOK 0 rfl
theorem area29300 : StrictCut c29300 := physical c29300 f29300 t29300 check29300
theorem check29303 : FifthStrict.CornerKernel.rawCheck f29303 t29303 c29303.box = true := check_of_batch batchCheckOK 1 rfl
theorem area29303 : StrictCut c29303 := physical c29303 f29303 t29303 check29303
theorem check29304 : FifthStrict.CornerKernel.rawCheck f29304 t29304 c29304.box = true := check_of_batch batchCheckOK 2 rfl
theorem area29304 : StrictCut c29304 := physical c29304 f29304 t29304 check29304
theorem check29451 : FifthStrict.CornerKernel.rawCheck f29451 t29451 c29451.box = true := check_of_batch batchCheckOK 3 rfl
theorem area29451 : StrictCut c29451 := physical c29451 f29451 t29451 check29451
theorem check29638 : FifthStrict.CornerKernel.rawCheck f29638 t29638 c29638.box = true := check_of_batch batchCheckOK 4 rfl
theorem area29638 : StrictCut c29638 := physical c29638 f29638 t29638 check29638
theorem check29644 : FifthStrict.CornerKernel.rawCheck f29644 t29644 c29644.box = true := check_of_batch batchCheckOK 5 rfl
theorem area29644 : StrictCut c29644 := physical c29644 f29644 t29644 check29644
theorem check29666 : FifthStrict.CornerKernel.rawCheck f29666 t29666 c29666.box = true := check_of_batch batchCheckOK 6 rfl
theorem area29666 : StrictCut c29666 := physical c29666 f29666 t29666 check29666
theorem check29695 : FifthStrict.CornerKernel.rawCheck f29695 t29695 c29695.box = true := check_of_batch batchCheckOK 7 rfl
theorem area29695 : StrictCut c29695 := physical c29695 f29695 t29695 check29695
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area29300
  · exact area29303
  · exact area29304
  · exact area29451
  · exact area29638
  · exact area29644
  · exact area29666
  · exact area29695
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0353
