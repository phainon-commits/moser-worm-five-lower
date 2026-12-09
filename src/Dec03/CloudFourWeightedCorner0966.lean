import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0966
def c19052 : Cut := ⟨19052,[(0,2358079250676146),(123799160660497704,127336279536511924),(0,14148475504056880),(-10878787173485114,-10198862975142295),(8610882487532388,9687242798473936),(-12918559768513574,-12238635570170754),(8693335110086227,10763603109415485),(-5439393586742557,-2719696793371279),(499995395238195,4305441243766194)]⟩
def f19052 : AnnotatedLeaf := [⟨⟨11227506657239933,[7, 9, 8, 10, 1, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨7744317141056326,[0, 8, 5, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨9984778332031736,[0, 2, 3, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨13341960517348436,[7, 0, 2, 5, 10, 1, 11, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21588773812444045,[9, 2, 10, 1, 11, 4, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8170257577807456,[7, 9, 3, 1, 11, 4]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩]
def t19052 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done (.branch (0,0) (.branch (2,2) (.branch (2,3) (.branch (0,3) .done .done) .done) .done) .done)) .done)
def c19207 : Cut := ⟨19207,[(66026219018932111,75458536021636699),(205152894808824767,208690013684838987),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f19207 : AnnotatedLeaf := [⟨⟨9762466675251485,[0, 2, 10, 1, 6, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨17260394835055727,[0, 9, 7, 8, 1, 6, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨8523408099192451,[0, 9, 2, 10, 11, 6, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14219285864054212,[0, 9, 7, 8, 10, 11, 6, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨18664550905883333,[0, 9, 8, 10, 1, 3, 6, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨3627487658490725,[0, 9, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t19207 : CornerProof.Search := (.branch (2,1) .done (.branch (1,3) .done (.branch (1,0) .done (.branch (2,3) (.branch (2,0) .done .done) (.branch (2,0) .done .done)))))
def c19342 : Cut := ⟨19342,[(0,9432317002704587),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]⟩
def f19342 : AnnotatedLeaf := [⟨⟨9891928034614862,[5, 0, 2, 7, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨10696560601200530,[0, 2, 7, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4289919181899134,[0, 2, 7, 10, 1, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨27611470291439649,[5, 9, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7975250793144093,[5, 9, 7, 1]⟩,.terminal⟩,⟨⟨11592465135629666,[5, 0, 7, 10, 1, 11, 8]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def t19342 : CornerProof.Search := (.branch (0,3) (.branch (0,1) .done (.branch (1,0) .done (.branch (0,0) .done (.branch (1,3) .done (.branch (1,1) .done .done))))) .done)
def c19906 : Cut := ⟨19906,[(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(0,2152720621883097)]⟩
def f19906 : AnnotatedLeaf := [⟨⟨16514441490578541,[0, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7814470677414925,[0, 2, 7, 10, 11, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9155234006489306,[0, 6, 2, 3, 4, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16463894169275392,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2909918318312760,[0, 6, 2, 10, 11, 8, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨19199635375857008,[0, 6, 2, 7, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t19906 : CornerProof.Search := (.branch (2,1) (.branch (0,1) .done (.branch (1,3) .done (.branch (0,3) .done (.branch (0,0) (.branch (2,0) .done .done) .done)))) .done)
def c20258 : Cut := ⟨20258,[(61310060517579817,62489100142917890),(206921454246831877,208690013684838987),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(6799241983428195,8159090380113834),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f20258 : AnnotatedLeaf := [⟨⟨15935161501422825,[0, 9, 2, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨19782596679091011,[0, 2, 10, 3, 6, 12]⟩,.terminal⟩,⟨⟨11871432052537307,[0, 9, 8, 10, 3, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨16601594230333134,[0, 9, 2, 10, 3, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨2810378969625001,[0, 7, 8, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5056430604918655,[0, 2, 10, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t20258 : CornerProof.Search := (.branch (1,1) (.branch (1,3) .done (.branch (0,0) (.branch (2,3) .done (.branch (1,0) .done (.branch (0,3) .done .done))) .done)) .done)
def c20352 : Cut := ⟨20352,[(61310060517579817,63668139768255964),(325414936593308252,339563412097365133),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-10878787173485114,-5439393586742557),(-6458161865649292,-2152720621883098),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f20352 : AnnotatedLeaf := [⟨⟨502490461489352,[0, 9, 6, 2, 1, 8, 5]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨25620144357574950,[0, 9, 6, 2, 7, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨7309594036513477,[0, 9, 2, 10, 1, 8, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨11254627334195958,[0, 9, 2, 7, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨10361654320656877,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨17009083527497318,[2, 1, 3, 5, 12, 0, 9, 6]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩]
def t20352 : CornerProof.Search := (.branch (2,1) .done (.branch (2,0) .done (.branch (1,3) (.branch (1,2) (.branch (0,3) .done (.branch (1,0) .done .done)) .done) .done)))
def c20360 : Cut := ⟨20360,[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-679924198342820,0),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-679924198342820,0),(-1076360310941549,0)]⟩
def f20360 : AnnotatedLeaf := [⟨⟨23317014581690146,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6757961153823425,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3630661791877434,[0, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6411810379527019,[0, 9, 2, 7, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨16929830893707278,[0, 9, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨15010315237302631,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t20360 : CornerProof.Search := (.branch (1,1) .done (.branch (0,3) .done (.branch (2,0) (.branch (1,0) (.branch (0,0) .done (.branch (2,1) .done .done)) .done) .done)))
def c20375 : Cut := ⟨20375,[(60131020892241743,61310060517579817),(332489174345336692,337794852659358022),(3537118876014220,4421398595017775),(-3399620991714099,-2719696793371279),(-2690900777353873,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]⟩
def f20375 : AnnotatedLeaf := [⟨⟨16620799957044845,[0, 9, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7314810069573101,[2, 7, 10, 1, 3, 4, 12, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨515018538903975,[0, 9, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨29852356783169724,[2, 7, 10, 1, 11, 5, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨7749399363163821,[2, 7, 10, 1, 3, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨10005209326072468,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t20375 : CornerProof.Search := (.branch (2,1) .done (.branch (1,3) (.branch (1,1) (.branch (2,3) .done (.branch (1,2) (.branch (1,0) .done .done) .done)) .done) .done))
def cuts : List Cut := [c19052,c19207,c19342,c19906,c20258,c20352,c20360,c20375]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f19052,t19052,c19052.box),(f19207,t19207,c19207.box),(f19342,t19342,c19342.box),(f19906,t19906,c19906.box),(f20258,t20258,c20258.box),(f20352,t20352,c20352.box),(f20360,t20360,c20360.box),(f20375,t20375,c20375.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check19052 : FifthStrict.CornerKernel.rawCheck f19052 t19052 c19052.box = true := check_of_batch batchCheckOK 0 rfl
theorem area19052 : StrictCut c19052 := physical c19052 f19052 t19052 check19052
theorem check19207 : FifthStrict.CornerKernel.rawCheck f19207 t19207 c19207.box = true := check_of_batch batchCheckOK 1 rfl
theorem area19207 : StrictCut c19207 := physical c19207 f19207 t19207 check19207
theorem check19342 : FifthStrict.CornerKernel.rawCheck f19342 t19342 c19342.box = true := check_of_batch batchCheckOK 2 rfl
theorem area19342 : StrictCut c19342 := physical c19342 f19342 t19342 check19342
theorem check19906 : FifthStrict.CornerKernel.rawCheck f19906 t19906 c19906.box = true := check_of_batch batchCheckOK 3 rfl
theorem area19906 : StrictCut c19906 := physical c19906 f19906 t19906 check19906
theorem check20258 : FifthStrict.CornerKernel.rawCheck f20258 t20258 c20258.box = true := check_of_batch batchCheckOK 4 rfl
theorem area20258 : StrictCut c20258 := physical c20258 f20258 t20258 check20258
theorem check20352 : FifthStrict.CornerKernel.rawCheck f20352 t20352 c20352.box = true := check_of_batch batchCheckOK 5 rfl
theorem area20352 : StrictCut c20352 := physical c20352 f20352 t20352 check20352
theorem check20360 : FifthStrict.CornerKernel.rawCheck f20360 t20360 c20360.box = true := check_of_batch batchCheckOK 6 rfl
theorem area20360 : StrictCut c20360 := physical c20360 f20360 t20360 check20360
theorem check20375 : FifthStrict.CornerKernel.rawCheck f20375 t20375 c20375.box = true := check_of_batch batchCheckOK 7 rfl
theorem area20375 : StrictCut c20375 := physical c20375 f20375 t20375 check20375
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area19052
  · exact area19207
  · exact area19342
  · exact area19906
  · exact area20258
  · exact area20352
  · exact area20360
  · exact area20375
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0966
