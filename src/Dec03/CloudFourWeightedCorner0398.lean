import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0398
def c28648 : Cut := ⟨28648,[(0,9432317002704587),(431528502873734856,438602740625763297),(0,14148475504056880),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,6458161865649291)]⟩
def f28648 : AnnotatedLeaf := [⟨⟨10996678380301830,[6, 1, 7, 8, 12, 0]⟩,.terminal⟩,⟨⟨22340108063581680,[8, 0, 6, 1, 11, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨21693388706486360,[0, 6, 10, 1, 7, 8]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4095303505421172,[4, 9, 6, 1, 7]⟩,.terminal⟩,⟨⟨12932115382136891,[8, 9, 6, 10, 1, 11]⟩,(.cut 0 2 true (.side 9 true) .terminal .terminal)⟩]
def t28648 : CornerProof.Search := (.branch (1,1) (.branch (1,3) .done .done) .done)
def c28663 : Cut := ⟨28663,[(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(0,7074237752028440),(-9518938776799475,-8159090380113836),(-2152720621883098,-1076360310941549),(-10878787173485114,-5439393586742557),(-4305441243766195,-308347415255220),(-5439393586742557,0),(0,2152720621883097)]⟩
def f28663 : AnnotatedLeaf := [⟨⟨18782421493231477,[0, 6, 2, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9240203465842937,[2, 7, 1, 3, 4, 12, 9, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨12847826647097256,[0, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨19189484857957303,[2, 7, 10, 1, 3, 4, 0]⟩,(.rotate 4 .terminal)⟩,⟨⟨11997657573798961,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t28663 : CornerProof.Search := (.branch (1,3) (.branch (0,1) .done .done) .done)
def c28790 : Cut := ⟨28790,[(67205258644270184,68384298269608258),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f28790 : AnnotatedLeaf := [⟨⟨4496116883071338,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩,⟨⟨26205223512560910,[0, 9, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨9425944678095785,[0, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨17375922559167244,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨14554386405032656,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t28790 : CornerProof.Search := (.branch (2,1) .done (.branch (2,0) .done .done))
def c28840 : Cut := ⟨28840,[(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f28840 : AnnotatedLeaf := [⟨⟨4683001058958754,[0, 2, 7, 10, 1, 3, 8, 4]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩,⟨⟨16264505202544005,[0, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨15564844555294986,[0, 9, 2, 7, 10, 1, 3, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4728094124846937,[0, 2, 7, 10, 1, 3, 8, 4, 12]⟩,(.cut 2 7 true (.side 10 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨30817149096283250,[0, 9, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t28840 : CornerProof.Search := (.branch (1,1) (.branch (1,0) .done .done) .done)
def c28849 : Cut := ⟨28849,[(66026219018932111,75458536021636699),(339563412097365133,343100530973379353),(0,14148475504056880),(10878787173485113,13598483966856391),(-9687242798473938,-8610882487532389),(8159090380113834,10878787173485113),(-8610882487532389,-7534522176590841),(0,5439393586742556),(-4305441243766195,0)]⟩
def f28849 : AnnotatedLeaf := [⟨⟨5862840758682380,[0, 9, 2, 7, 1, 8, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9698209171652975,[0, 2, 7, 11, 5]⟩,.terminal⟩,⟨⟨25554057671951787,[0, 6, 2, 7, 1, 3, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨15871305286565512,[0, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨15071181149075280,[0, 9, 6, 2, 7, 1, 3, 8, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t28849 : CornerProof.Search := (.branch (1,1) (.branch (1,0) .done .done) .done)
def c28919 : Cut := ⟨28919,[(56593902016227524,58951981266903670),(83122293586334172,84890853024341283),(3537118876014220,10611356628042660),(10878787173485113,11558711371827932),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-6996342021120067,-6458161865649292),(0,5439393586742556),(-2152720621883098,0)]⟩
def f28919 : AnnotatedLeaf := [⟨⟨12794429447899360,[0, 9, 2, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2370171633657519,[0, 9, 8, 2, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨7454023107468962,[2, 10, 11, 4, 0, 9]⟩,(.rotate 1 .terminal)⟩,⟨⟨25333220457660740,[0, 2, 10, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨24105749391241352,[0, 9, 2, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t28919 : CornerProof.Search := (.branch (0,3) .done (.branch (2,3) .done .done))
def c28949 : Cut := ⟨28949,[(66026219018932111,75458536021636699),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(-679924198342820,0),(-8610882487532389,-7534522176590841),(0,5439393586742556),(-4305441243766195,0)]⟩
def f28949 : AnnotatedLeaf := [⟨⟨366139911882787,[0, 9, 2, 1, 3, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨13274209963095553,[0, 8, 2, 1, 3, 7]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨35220101089422273,[0, 2, 1, 7, 4]⟩,.terminal⟩,⟨⟨22831003161644533,[0, 8, 5, 1, 3, 7, 4]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨366139911882787,[0, 2, 10, 1, 7]⟩,.terminal⟩]
def t28949 : CornerProof.Search := (.branch (0,3) (.branch (1,1) .done .done) .done)
def c29045 : Cut := ⟨29045,[(56593902016227524,66026219018932111),(84890853024341283,86659412462348393),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-7534522176590841,-6996342021120067),(2039772595028458,2719696793371278),(-10763603109415486,-8610882487532389),(0,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f29045 : AnnotatedLeaf := [⟨⟨13349825302157475,[0, 8, 2, 10, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3488691830575651,[0, 9, 2, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16164276315664703,[0, 9, 2, 1, 7, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨27595633967064171,[5, 10, 1, 7, 12, 0, 9, 8]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11459166622465934,[0, 9, 5, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t29045 : CornerProof.Search := (.branch (0,1) .done (.branch (1,0) .done .done))
def cuts : List Cut := [c28648,c28663,c28790,c28840,c28849,c28919,c28949,c29045]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f28648,t28648,c28648.box),(f28663,t28663,c28663.box),(f28790,t28790,c28790.box),(f28840,t28840,c28840.box),(f28849,t28849,c28849.box),(f28919,t28919,c28919.box),(f28949,t28949,c28949.box),(f29045,t29045,c29045.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check28648 : FifthStrict.CornerKernel.rawCheck f28648 t28648 c28648.box = true := check_of_batch batchCheckOK 0 rfl
theorem area28648 : StrictCut c28648 := physical c28648 f28648 t28648 check28648
theorem check28663 : FifthStrict.CornerKernel.rawCheck f28663 t28663 c28663.box = true := check_of_batch batchCheckOK 1 rfl
theorem area28663 : StrictCut c28663 := physical c28663 f28663 t28663 check28663
theorem check28790 : FifthStrict.CornerKernel.rawCheck f28790 t28790 c28790.box = true := check_of_batch batchCheckOK 2 rfl
theorem area28790 : StrictCut c28790 := physical c28790 f28790 t28790 check28790
theorem check28840 : FifthStrict.CornerKernel.rawCheck f28840 t28840 c28840.box = true := check_of_batch batchCheckOK 3 rfl
theorem area28840 : StrictCut c28840 := physical c28840 f28840 t28840 check28840
theorem check28849 : FifthStrict.CornerKernel.rawCheck f28849 t28849 c28849.box = true := check_of_batch batchCheckOK 4 rfl
theorem area28849 : StrictCut c28849 := physical c28849 f28849 t28849 check28849
theorem check28919 : FifthStrict.CornerKernel.rawCheck f28919 t28919 c28919.box = true := check_of_batch batchCheckOK 5 rfl
theorem area28919 : StrictCut c28919 := physical c28919 f28919 t28919 check28919
theorem check28949 : FifthStrict.CornerKernel.rawCheck f28949 t28949 c28949.box = true := check_of_batch batchCheckOK 6 rfl
theorem area28949 : StrictCut c28949 := physical c28949 f28949 t28949 check28949
theorem check29045 : FifthStrict.CornerKernel.rawCheck f29045 t29045 c29045.box = true := check_of_batch batchCheckOK 7 rfl
theorem area29045 : StrictCut c29045 := physical c29045 f29045 t29045 check29045
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area28648
  · exact area28663
  · exact area28790
  · exact area28840
  · exact area28849
  · exact area28919
  · exact area28949
  · exact area29045
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0398
