import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner1027
def c25489 : Cut := ⟨25489,[(71190887830720333,71232063598742005),(344728080908981231,344769256677002903),(3762589149724788,3886116453789807),(-16318180760227671,-13935491528299065),(-7534522176590841,-6996342021120067),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f25489 : AnnotatedLeaf := [⟨⟨5755340267922611,[4, 0, 9, 6, 2, 1, 8, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨30879666913388903,[4, 0, 9, 6, 2, 7, 1, 8, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 7 true) .terminal .terminal))⟩,⟨⟨3449602678968994,[4, 0, 9, 6, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 1 6 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨21203265540225942,[4, 0, 6, 2, 7, 10, 1, 11]⟩,(.rotate 2 .terminal)⟩,⟨⟨3048349318050446,[4, 0, 9, 6, 2, 7, 10, 1, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 4 true (.side 7 true) .terminal .terminal))⟩,⟨⟨7721369319371037,[0, 6, 2, 7, 10, 1, 11, 3, 8, 5, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 3 6 true (.side 4 true) .terminal .terminal))⟩]
def t25489 : CornerProof.Search := (.branch (0,0) .done (.branch (0,1) (.branch (2,3) (.branch (2,1) (.branch (1,1) .done (.branch (0,3) .done .done)) (.branch (1,0) .done (.branch (1,1) .done .done))) .done) .done))
def c26549 : Cut := ⟨26549,[(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f26549 : AnnotatedLeaf := [⟨⟨14999973618474217,[4, 0, 6, 2, 10, 1]⟩,.terminal⟩,⟨⟨13089219587124315,[4, 0, 6, 2, 10, 1, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨11618355261867375,[9, 2, 7, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨17757046253527405,[2, 7, 10, 1, 5, 12, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨12172750681839692,[4, 0, 6, 2, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2420248635094930,[2, 1, 8, 4, 12, 9]⟩,.terminal⟩]
def t26549 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) .done (.branch (0,0) .done (.branch (1,2) (.branch (2,0) (.branch (1,3) .done .done) (.branch (1,3) .done (.branch (0,1) .done .done))) .done))))
def c26690 : Cut := ⟨26690,[(0,2358079250676146),(309497901651244261,311266461089251372),(0,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(11839963420357033,12916323731298582),(-5439393586742557,0),(0,6458161865649291)]⟩
def f26690 : AnnotatedLeaf := [⟨⟨12498696435056419,[2, 7, 10, 1, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13614041849927526,[5, 0, 7, 10, 1, 11]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨307621795283258,[5, 9, 7, 10, 1]⟩,.terminal⟩,⟨⟨4813272397952856,[0, 7, 10, 1, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9972532288040178,[0, 7, 10, 1, 11, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨30851429271667696,[5, 9, 7, 10, 1, 11]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩]
def t26690 : CornerProof.Search := (.branch (1,3) .done (.branch (2,2) (.branch (1,0) (.branch (0,0) .done (.branch (2,1) .done (.branch (2,0) .done .done))) (.branch (0,0) .done (.branch (2,0) .done .done))) .done))
def c26817 : Cut := ⟨26817,[(61310060517579817,62489100142917890),(330720614907329582,339563412097365133),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-4079545190056918,0),(-5381801554707744,-4305441243766195),(0,679924198342819),(-1076360310941549,-538180155470775)]⟩
def f26817 : AnnotatedLeaf := [⟨⟨690595873286045,[0, 6, 2, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨12571145001028452,[0, 2, 7, 10, 1, 11, 3, 8, 4, 12]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨9272254962629128,[0, 2, 10, 1, 11, 3, 8, 5]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨23600844112059756,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9403732761788728,[0, 9, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16519021327135824,[0, 9, 6, 2, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩]
def t26817 : CornerProof.Search := (.branch (2,0) (.branch (0,1) (.branch (2,3) .done (.branch (1,3) (.branch (1,0) .done .done) (.branch (1,2) (.branch (2,1) (.branch (0,3) .done .done) .done) .done))) .done) .done)
def c28023 : Cut := ⟨28023,[(58951981266903670,61310060517579817),(328952055469322472,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-10878787173485114,-2719696793371279),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,0)]⟩
def f28023 : AnnotatedLeaf := [⟨⟨2918869387611663,[0, 2, 10, 1, 11, 5]⟩,.terminal⟩,⟨⟨11040207425114741,[0, 6, 2, 10, 1, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨7743816917238515,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14029010293007283,[2, 7, 10, 1, 11, 8, 4, 0]⟩,(.rotate 7 .terminal)⟩,⟨⟨27779313053260531,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8546376961695199,[0, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t28023 : CornerProof.Search := (.branch (0,3) .done (.branch (2,0) (.branch (0,0) .done (.branch (1,0) (.branch (2,1) .done (.branch (1,2) (.branch (0,1) .done .done) .done)) (.branch (1,3) .done .done))) .done))
def c28057 : Cut := ⟨28057,[(0,2358079250676146),(309497901651244261,311266461089251372),(0,14148475504056880),(-14958332363542032,-13598483966856393),(8610882487532388,9687242798473936),(-8159090380113836,-5439393586742557),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]⟩
def f28057 : AnnotatedLeaf := [⟨⟨37785849391984,[0, 2, 7, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14750898906577151,[5, 0, 2, 7, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨16595149399122381,[0, 2, 7, 10, 1, 4, 12]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5105270233351246,[5, 0, 2, 7, 1, 11, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨26254299823984692,[9, 7, 10, 1, 11, 8, 5]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9314189825500478,[5, 0, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t28057 : CornerProof.Search := (.branch (0,3) (.branch (1,0) (.branch (2,2) (.branch (0,1) .done (.branch (2,3) (.branch (1,3) .done (.branch (0,0) .done .done)) (.branch (0,0) .done .done))) .done) .done) .done)
def c28138 : Cut := ⟨28138,[(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(0,7074237752028440),(1359848396685639,2719696793371278),(-3229080932824647,-2690900777353873),(-5439393586742557,0),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f28138 : AnnotatedLeaf := [⟨⟨5826131149862683,[0, 9, 2, 10, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18157253373923609,[0, 9, 2, 1, 11, 3, 8, 5, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨1269418671673790,[0, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6960770271498543,[0, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨14631063495550248,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 4 9 true (.side 10 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨25212957075419059,[0, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 3 8 true (.side 10 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t28138 : CornerProof.Search := (.branch (1,0) (.branch (2,1) .done (.branch (0,3) (.branch (2,0) .done (.branch (0,1) (.branch (2,3) .done (.branch (1,1) (.branch (1,3) .done .done) .done)) .done)) .done)) .done)
def c28309 : Cut := ⟨28309,[(63668139768255964,64847179393594037),(311266461089251372,321877817717294032),(7074237752028440,7958517471031995),(18357953355256127,19037877553598947),(-6458161865649292,-5919981710178518),(9518938776799473,10878787173485113),(-11642390864992261,-8885486772651527),(4079545190056917,4759469388399736),(-2152720621883098,-1614540466412324)]⟩
def f28309 : AnnotatedLeaf := [⟨⟨24137334924976490,[0, 9, 2, 3, 4]⟩,.terminal⟩,⟨⟨15080903967377315,[0, 6, 7, 3, 11, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4610940226940035,[0, 6, 2, 10, 3, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2494124388839747,[0, 6, 2, 10, 3, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨25250228365150567,[0, 2, 10, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨484062164643779,[0, 9, 6, 7, 10, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t28309 : CornerProof.Search := (.branch (0,0) (.branch (0,3) .done (.branch (1,0) .done (.branch (1,1) (.branch (2,1) (.branch (1,2) (.branch (0,1) (.branch (2,0) .done .done) .done) .done) .done) .done))) .done)
def cuts : List Cut := [c25489,c26549,c26690,c26817,c28023,c28057,c28138,c28309]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f25489,t25489,c25489.box),(f26549,t26549,c26549.box),(f26690,t26690,c26690.box),(f26817,t26817,c26817.box),(f28023,t28023,c28023.box),(f28057,t28057,c28057.box),(f28138,t28138,c28138.box),(f28309,t28309,c28309.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check25489 : FifthStrict.CornerKernel.rawCheck f25489 t25489 c25489.box = true := check_of_batch batchCheckOK 0 rfl
theorem area25489 : StrictCut c25489 := physical c25489 f25489 t25489 check25489
theorem check26549 : FifthStrict.CornerKernel.rawCheck f26549 t26549 c26549.box = true := check_of_batch batchCheckOK 1 rfl
theorem area26549 : StrictCut c26549 := physical c26549 f26549 t26549 check26549
theorem check26690 : FifthStrict.CornerKernel.rawCheck f26690 t26690 c26690.box = true := check_of_batch batchCheckOK 2 rfl
theorem area26690 : StrictCut c26690 := physical c26690 f26690 t26690 check26690
theorem check26817 : FifthStrict.CornerKernel.rawCheck f26817 t26817 c26817.box = true := check_of_batch batchCheckOK 3 rfl
theorem area26817 : StrictCut c26817 := physical c26817 f26817 t26817 check26817
theorem check28023 : FifthStrict.CornerKernel.rawCheck f28023 t28023 c28023.box = true := check_of_batch batchCheckOK 4 rfl
theorem area28023 : StrictCut c28023 := physical c28023 f28023 t28023 check28023
theorem check28057 : FifthStrict.CornerKernel.rawCheck f28057 t28057 c28057.box = true := check_of_batch batchCheckOK 5 rfl
theorem area28057 : StrictCut c28057 := physical c28057 f28057 t28057 check28057
theorem check28138 : FifthStrict.CornerKernel.rawCheck f28138 t28138 c28138.box = true := check_of_batch batchCheckOK 6 rfl
theorem area28138 : StrictCut c28138 := physical c28138 f28138 t28138 check28138
theorem check28309 : FifthStrict.CornerKernel.rawCheck f28309 t28309 c28309.box = true := check_of_batch batchCheckOK 7 rfl
theorem area28309 : StrictCut c28309 := physical c28309 f28309 t28309 check28309
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area25489
  · exact area26549
  · exact area26690
  · exact area26817
  · exact area28023
  · exact area28057
  · exact area28138
  · exact area28309
#print axioms covers
end FifthStrict.CloudFourWeightedCorner1027
