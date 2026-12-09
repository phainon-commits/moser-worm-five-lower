import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0387
def c20195 : Cut := ⟨20195,[(0,4716158501352293),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(0,1359848396685639),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f20195 : AnnotatedLeaf := [⟨⟨17965829745545381,[0, 9, 2, 1, 11, 4, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11686927646254470,[0, 9, 2, 3, 10, 1, 11, 4, 7]⟩,(.cut 2 7 true (.side 3 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨15647599819743785,[0, 2, 5, 10, 1, 4, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨22076277591410201,[7, 0, 9, 8, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨4680959234974096,[0, 9, 5, 10, 1, 11, 4, 7, 12]⟩,(.cut 1 6 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t20195 : CornerProof.Search := (.branch (1,0) .done (.branch (2,0) .done .done))
def c20279 : Cut := ⟨20279,[(63668139768255964,64847179393594037),(208690013684838987,212227132560853208),(5305678314021330,7074237752028440),(18357953355256127,19037877553598947),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-9421366849720612,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f20279 : AnnotatedLeaf := [⟨⟨3258909317991833,[0, 7, 8, 3, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨11643074115098928,[0, 9, 8, 3, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨21555730938006825,[0, 9, 7, 8, 3, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨28170622033856281,[0, 2, 10, 3, 6]⟩,.terminal⟩,⟨⟨7429257632974067,[0, 2, 3, 11, 6, 12]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩]
def t20279 : CornerProof.Search := (.branch (0,0) (.branch (0,1) .done .done) .done)
def c20289 : Cut := ⟨20289,[(66026219018932111,75458536021636699),(206921454246831877,208690013684838987),(0,7074237752028440),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(8159090380113834,10878787173485113),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,-1614540466412324)]⟩
def f20289 : AnnotatedLeaf := [⟨⟨12291393426074153,[0, 2, 10, 11, 6, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨667827258859897,[0, 9, 7, 8, 1, 3, 6, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨21140488654929235,[0, 7, 8, 1, 6, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨14455195206719789,[0, 9, 8, 1, 6, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨23502689491344860,[0, 9, 8, 10, 11, 6, 12]⟩,(.rotate 3 .terminal)⟩]
def t20289 : CornerProof.Search := (.branch (0,1) .done (.branch (1,3) .done .done))
def c20313 : Cut := ⟨20313,[(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(-2152720621883098,0)]⟩
def f20313 : AnnotatedLeaf := [⟨⟨20759699599800353,[0, 9, 2, 10, 1, 4, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1359230682960749,[0, 9, 8, 2, 10, 1, 4, 7]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14182690982576486,[0, 8, 10, 1, 4]⟩,.terminal⟩,⟨⟨16350897069648710,[0, 9, 8, 5, 3, 1, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨19405075702941637,[2, 3, 1, 6, 4, 7, 0]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩]
def t20313 : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) .done .done))
def c20339 : Cut := ⟨20339,[(58951981266903670,61310060517579817),(325414936593308252,328952055469322472),(0,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-2152720621883098,-100835235368855),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f20339 : AnnotatedLeaf := [⟨⟨6471626691786406,[9, 2, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨35755842852748,[9, 2, 1, 11, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨1353817644439025,[0, 2, 7, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨39224840121382975,[2, 7, 10, 1, 3, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨24971553737466779,[9, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t20339 : CornerProof.Search := (.branch (1,3) .done (.branch (2,0) .done .done))
def c20371 : Cut := ⟨20371,[(60131020892241743,61310060517579817),(330720614907329582,332489174345336692),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549),(-9518938776799475,-5439393586742557),(-4305441243766195,-1076360310941549),(-2039772595028460,-1359848396685640),(-538180155470775,0)]⟩
def f20371 : AnnotatedLeaf := [⟨⟨797647373070312,[0, 6, 2, 7, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨9161459422319988,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10596537278811636,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20542399311970258,[0, 9, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨30959550651755739,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t20371 : CornerProof.Search := (.branch (1,3) .done (.branch (2,0) .done .done))
def c20423 : Cut := ⟨20423,[(0,9432317002704587),(313035020527258482,314803579965265592),(0,14148475504056880),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-10198862975142295,-9518938776799475),(12916323731298582,16222592758856657),(-5439393586742557,0),(0,6458161865649291)]⟩
def f20423 : AnnotatedLeaf := [⟨⟨23368193583230193,[4, 0, 7, 10, 1, 11, 8]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11997067566218978,[0, 7, 1, 8, 5, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10651074223570967,[5, 0, 7, 1, 11, 8]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10437409261902485,[5, 0, 7, 10, 1, 8]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15603849403005311,[4, 9, 7, 1, 11, 8]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t20423 : CornerProof.Search := (.branch (0,0) .done (.branch (0,3) .done .done))
def c20425 : Cut := ⟨20425,[(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,14148475504056880),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,6458161865649291)]⟩
def f20425 : AnnotatedLeaf := [⟨⟨5127186977796259,[0, 7, 10, 1, 8, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14141377539526997,[0, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11627085388045955,[5, 0, 7, 10, 1, 8]⟩,.terminal⟩,⟨⟨19052328685030925,[4, 0, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨22109615447527797,[5, 9, 7, 1, 11, 8]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t20425 : CornerProof.Search := (.branch (0,1) (.branch (0,0) .done .done) .done)
def cuts : List Cut := [c20195,c20279,c20289,c20313,c20339,c20371,c20423,c20425]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f20195,t20195,c20195.box),(f20279,t20279,c20279.box),(f20289,t20289,c20289.box),(f20313,t20313,c20313.box),(f20339,t20339,c20339.box),(f20371,t20371,c20371.box),(f20423,t20423,c20423.box),(f20425,t20425,c20425.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check20195 : FifthStrict.CornerKernel.rawCheck f20195 t20195 c20195.box = true := check_of_batch batchCheckOK 0 rfl
theorem area20195 : StrictCut c20195 := physical c20195 f20195 t20195 check20195
theorem check20279 : FifthStrict.CornerKernel.rawCheck f20279 t20279 c20279.box = true := check_of_batch batchCheckOK 1 rfl
theorem area20279 : StrictCut c20279 := physical c20279 f20279 t20279 check20279
theorem check20289 : FifthStrict.CornerKernel.rawCheck f20289 t20289 c20289.box = true := check_of_batch batchCheckOK 2 rfl
theorem area20289 : StrictCut c20289 := physical c20289 f20289 t20289 check20289
theorem check20313 : FifthStrict.CornerKernel.rawCheck f20313 t20313 c20313.box = true := check_of_batch batchCheckOK 3 rfl
theorem area20313 : StrictCut c20313 := physical c20313 f20313 t20313 check20313
theorem check20339 : FifthStrict.CornerKernel.rawCheck f20339 t20339 c20339.box = true := check_of_batch batchCheckOK 4 rfl
theorem area20339 : StrictCut c20339 := physical c20339 f20339 t20339 check20339
theorem check20371 : FifthStrict.CornerKernel.rawCheck f20371 t20371 c20371.box = true := check_of_batch batchCheckOK 5 rfl
theorem area20371 : StrictCut c20371 := physical c20371 f20371 t20371 check20371
theorem check20423 : FifthStrict.CornerKernel.rawCheck f20423 t20423 c20423.box = true := check_of_batch batchCheckOK 6 rfl
theorem area20423 : StrictCut c20423 := physical c20423 f20423 t20423 check20423
theorem check20425 : FifthStrict.CornerKernel.rawCheck f20425 t20425 c20425.box = true := check_of_batch batchCheckOK 7 rfl
theorem area20425 : StrictCut c20425 := physical c20425 f20425 t20425 check20425
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area20195
  · exact area20279
  · exact area20289
  · exact area20313
  · exact area20339
  · exact area20371
  · exact area20423
  · exact area20425
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0387
