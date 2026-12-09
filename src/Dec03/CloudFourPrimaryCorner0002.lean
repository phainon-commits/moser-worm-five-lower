import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0002
def c603 : Cut := ⟨603,[(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(5096664611068079,8610882487532388),(-5439393586742557,0),(8610882487532388,14318132165712433),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f603 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 2, 1, 6, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t603 : CornerProof.Search := (.branch (1,1) .done .done)
def c619 : Cut := ⟨619,[(0,18864634005409174),(113187804032455044,120262041784483484),(0,7074237752028440),(-21335895468388094,-16107341320936604),(10763603109415485,12916323731298582),(-10878787173485114,-5439393586742557),(12916323731298582,15069044353181679),(0,5439393586742556),(0,4305441243766194)]⟩
def f619 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 10, 1, 11, 6, 4]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def t619 : CornerProof.Search := (.branch (2,1) .done .done)
def c623 : Cut := ⟨623,[(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(3229080932824645,3767261088295419),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194),(0,5377782182112308),(0,2708508771032980)]⟩
def f623 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 4]⟩,(.rotate 4 .terminal)⟩]
def t623 : CornerProof.Search := (.branch (2,0) .done .done)
def c633 : Cut := ⟨633,[(4716158501352293,9432317002704587),(120262041784483484,123799160660497704),(14148475504056880,21222713256085320),(-1359848396685640,0),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(1633013871795826,4305441243766194)]⟩
def f633 : AnnotatedLeaf := [⟨⟨72057594037927936,[9, 5, 1, 6, 4, 12, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩]
def t633 : CornerProof.Search := (.branch (1,1) .done .done)
def c637 : Cut := ⟨637,[(4716158501352293,9432317002704587),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-1359848396685640,0),(8610882487532388,11868124248682997),(1359848396685639,2719696793371278),(10763603109415485,12916323731298582),(0,2719696793371278),(4305441243766194,8610882487532388)]⟩
def f637 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 1, 11, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t637 : CornerProof.Search := (.branch (0,3) .done .done)
def c675 : Cut := ⟨675,[(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(17685594380071100,21222713256085320),(4079545190056917,5439393586742556),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(8632497604015945,12916323731298582),(-6799241983428197,-5439393586742557),(809360263721231,4305441243766194)]⟩
def f675 : AnnotatedLeaf := [⟨⟨72057594037927936,[9, 2, 1, 6, 4, 7, 12, 0]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩]
def t675 : CornerProof.Search := (.branch (1,1) .done .done)
def c738 : Cut := ⟨738,[(63078619955586927,63668139768255964),(212227132560853208,215764251436867428),(7958517471031995,8400657330533772),(16318180760227669,17678029156913308),(-8220390856225811,-6458161865649292),(5439393586742556,6799241983428195),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f738 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 11, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t738 : CornerProof.Search := (.branch (1,1) .done .done)
def c775 : Cut := ⟨775,[(0,1179039625338073),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(8072702332061613,8610882487532388),(14958332363542030,16318180760227669),(9687242798473936,10225422953944710),(1359848396685639,2719696793371278),(230835781924561,2152720621883097)]⟩
def f775 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 1, 6, 4, 12]⟩,(.rotate 6 .terminal)⟩]
def t775 : CornerProof.Search := (.branch (2,3) .done .done)
def cuts : List Cut := [c603,c619,c623,c633,c637,c675,c738,c775]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f603,t603,c603.box),(f619,t619,c619.box),(f623,t623,c623.box),(f633,t633,c633.box),(f637,t637,c637.box),(f675,t675,c675.box),(f738,t738,c738.box),(f775,t775,c775.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check603 : FifthStrict.CornerKernel.rawCheck f603 t603 c603.box = true := check_of_batch batchCheckOK 0 rfl
theorem area603 : StrictCut c603 := physical c603 f603 t603 check603
theorem check619 : FifthStrict.CornerKernel.rawCheck f619 t619 c619.box = true := check_of_batch batchCheckOK 1 rfl
theorem area619 : StrictCut c619 := physical c619 f619 t619 check619
theorem check623 : FifthStrict.CornerKernel.rawCheck f623 t623 c623.box = true := check_of_batch batchCheckOK 2 rfl
theorem area623 : StrictCut c623 := physical c623 f623 t623 check623
theorem check633 : FifthStrict.CornerKernel.rawCheck f633 t633 c633.box = true := check_of_batch batchCheckOK 3 rfl
theorem area633 : StrictCut c633 := physical c633 f633 t633 check633
theorem check637 : FifthStrict.CornerKernel.rawCheck f637 t637 c637.box = true := check_of_batch batchCheckOK 4 rfl
theorem area637 : StrictCut c637 := physical c637 f637 t637 check637
theorem check675 : FifthStrict.CornerKernel.rawCheck f675 t675 c675.box = true := check_of_batch batchCheckOK 5 rfl
theorem area675 : StrictCut c675 := physical c675 f675 t675 check675
theorem check738 : FifthStrict.CornerKernel.rawCheck f738 t738 c738.box = true := check_of_batch batchCheckOK 6 rfl
theorem area738 : StrictCut c738 := physical c738 f738 t738 check738
theorem check775 : FifthStrict.CornerKernel.rawCheck f775 t775 c775.box = true := check_of_batch batchCheckOK 7 rfl
theorem area775 : StrictCut c775 := physical c775 f775 t775 check775
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area603
  · exact area619
  · exact area623
  · exact area633
  · exact area637
  · exact area675
  · exact area738
  · exact area775
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0002
