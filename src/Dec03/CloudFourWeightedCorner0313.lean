import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0313
def c7250 : Cut := ⟨7250,[(58951981266903670,61310060517579817),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-2039772595028460,-1359848396685640),(-3229080932824647,-2152720621883098),(-6119317785085377,-5439393586742557),(-3229080932824647,-2152720621883098),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]⟩
def f7250 : AnnotatedLeaf := [⟨⟨32702332769812854,[0, 9, 6, 2, 10, 1, 3, 8, 4, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨8888701622209530,[0, 9, 6, 2, 10, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨5923933276577962,[0, 9, 6, 2, 10, 1, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨24542626369327588,[0, 6, 2, 1, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t7250 : CornerProof.Search := (.branch (1,0) .done (.branch (1,1) .done .done))
def c7337 : Cut := ⟨7337,[(61310060517579817,63668139768255964),(311266461089251372,313035020527258482),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-12916323731298583,-11839963420357035),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f7337 : AnnotatedLeaf := [⟨⟨7011667446392834,[0, 6, 7, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9329733224995211,[0, 9, 7, 1, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨46963754311980744,[0, 9, 6, 7, 10, 1, 5, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨8752439054559145,[0, 9, 6, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t7337 : CornerProof.Search := (.branch (1,1) .done (.branch (1,0) .done .done))
def c7432 : Cut := ⟨7432,[(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-10198862975142295,-9858900875970885),(-7534522176590841,-6996342021120067),(-11218749272656524,-10878787173485114),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f7432 : AnnotatedLeaf := [⟨⟨14483126834294312,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨6069029744969427,[6, 2, 7, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨13211785375242376,[0, 6, 2, 1, 11, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨38293652083421819,[0, 6, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t7432 : CornerProof.Search := (.branch (2,1) (.branch (2,0) .done .done) .done)
def c7497 : Cut := ⟨7497,[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f7497 : AnnotatedLeaf := [⟨⟨8101483432157055,[0, 8, 5, 1, 11, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨14512662521514518,[0, 8, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨26776331152055626,[0, 8, 10, 1, 6, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨22667116932200735,[0, 2, 1, 11, 6, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def t7497 : CornerProof.Search := (.branch (2,0) (.branch (2,1) .done .done) .done)
def c7534 : Cut := ⟨7534,[(56593902016227524,58951981266903670),(311266461089251372,339563412097365133),(0,7074237752028440),(-10878787173485114,0),(-4305441243766195,-2152720621883098),(-10878787173485114,0),(-8610882487532389,0),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f7534 : AnnotatedLeaf := [⟨⟨21761229756658176,[0, 9, 2, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1354204665776603,[0, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨6896176489030198,[0, 2, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨42045983126462957,[2, 10, 1, 4, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩]
def t7534 : CornerProof.Search := (.branch (0,3) .done (.branch (0,0) .done .done))
def c7569 : Cut := ⟨7569,[(66026219018932111,70742377520284405),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f7569 : AnnotatedLeaf := [⟨⟨12665786911426679,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨13867749446643416,[0, 6, 2, 10, 1, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨24377577753985352,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨21146479925872487,[0, 9, 6, 2, 7, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t7569 : CornerProof.Search := (.branch (2,1) .done (.branch (1,1) .done .done))
def c7882 : Cut := ⟨7882,[(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(0,7074237752028440),(-21757574346970227,-19037877553598949),(6458161865649291,6996342021120065),(-21757574346970227,-16318180760227671),(8610882487532388,12257696425089651),(-8159090380113836,-5439393586742557),(129496143397441,4305441243766194)]⟩
def f7882 : AnnotatedLeaf := [⟨⟨1044465962495698,[5, 6, 2, 1, 11, 8]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨16349323259737327,[4, 9, 2, 7, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10608514774746751,[4, 6, 2, 7, 10, 1]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨44055290040948157,[5, 9, 2, 7, 10, 1, 11, 8]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩]
def t7882 : CornerProof.Search := (.branch (1,0) (.branch (1,3) .done .done) .done)
def c7897 : Cut := ⟨7897,[(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f7897 : AnnotatedLeaf := [⟨⟨16941937451126609,[4, 0, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨34484756837867225,[2, 7, 1, 8, 5, 12, 0]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨14101468383152874,[0, 2, 7, 10, 1, 11, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6529431365781226,[0, 2, 7, 1, 11, 4]⟩,.terminal⟩]
def t7897 : CornerProof.Search := (.branch (1,0) (.branch (0,0) .done .done) .done)
def cuts : List Cut := [c7250,c7337,c7432,c7497,c7534,c7569,c7882,c7897]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f7250,t7250,c7250.box),(f7337,t7337,c7337.box),(f7432,t7432,c7432.box),(f7497,t7497,c7497.box),(f7534,t7534,c7534.box),(f7569,t7569,c7569.box),(f7882,t7882,c7882.box),(f7897,t7897,c7897.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check7250 : FifthStrict.CornerKernel.rawCheck f7250 t7250 c7250.box = true := check_of_batch batchCheckOK 0 rfl
theorem area7250 : StrictCut c7250 := physical c7250 f7250 t7250 check7250
theorem check7337 : FifthStrict.CornerKernel.rawCheck f7337 t7337 c7337.box = true := check_of_batch batchCheckOK 1 rfl
theorem area7337 : StrictCut c7337 := physical c7337 f7337 t7337 check7337
theorem check7432 : FifthStrict.CornerKernel.rawCheck f7432 t7432 c7432.box = true := check_of_batch batchCheckOK 2 rfl
theorem area7432 : StrictCut c7432 := physical c7432 f7432 t7432 check7432
theorem check7497 : FifthStrict.CornerKernel.rawCheck f7497 t7497 c7497.box = true := check_of_batch batchCheckOK 3 rfl
theorem area7497 : StrictCut c7497 := physical c7497 f7497 t7497 check7497
theorem check7534 : FifthStrict.CornerKernel.rawCheck f7534 t7534 c7534.box = true := check_of_batch batchCheckOK 4 rfl
theorem area7534 : StrictCut c7534 := physical c7534 f7534 t7534 check7534
theorem check7569 : FifthStrict.CornerKernel.rawCheck f7569 t7569 c7569.box = true := check_of_batch batchCheckOK 5 rfl
theorem area7569 : StrictCut c7569 := physical c7569 f7569 t7569 check7569
theorem check7882 : FifthStrict.CornerKernel.rawCheck f7882 t7882 c7882.box = true := check_of_batch batchCheckOK 6 rfl
theorem area7882 : StrictCut c7882 := physical c7882 f7882 t7882 check7882
theorem check7897 : FifthStrict.CornerKernel.rawCheck f7897 t7897 c7897.box = true := check_of_batch batchCheckOK 7 rfl
theorem area7897 : StrictCut c7897 := physical c7897 f7897 t7897 check7897
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area7250
  · exact area7337
  · exact area7432
  · exact area7497
  · exact area7534
  · exact area7569
  · exact area7882
  · exact area7897
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0313
