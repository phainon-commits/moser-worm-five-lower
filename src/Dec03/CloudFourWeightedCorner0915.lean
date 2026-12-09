import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0915
def c34336 : Cut := ⟨34336,[(0,4716158501352293),(116724922908469264,120262041784483484),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(7534522176590839,8072702332061613),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(2719696793371278,4079545190056917),(-269090077735388,0)]⟩
def f34336 : AnnotatedLeaf := [⟨⟨16403598048373011,[4, 0, 9, 8, 5, 10, 1, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨55653995989554924,[4, 0, 9, 8, 5, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t34336 : CornerProof.Search := (.branch (1,1) .done (.branch (1,0) (.branch (0,0) .done (.branch (2,3) (.branch (0,1) (.branch (0,3) .done .done) .done) .done)) .done))
def c34481 : Cut := ⟨34481,[(0,2358079250676146),(309497901651244261,310382181370247816),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-10878787173485114,-8159090380113836),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f34481 : AnnotatedLeaf := [⟨⟨19279057707550812,[4, 12, 9, 7, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨52778536330377123,[4, 0, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t34481 : CornerProof.Search := (.branch (2,0) (.branch (0,1) (.branch (1,1) .done (.branch (2,1) .done (.branch (0,0) .done (.branch (2,3) .done .done)))) .done) .done)
def c34527 : Cut := ⟨34527,[(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(-5233343455439221,-4305441243766195),(-16318180760227671,-13598483966856393),(-8610882487532389,-5954219155409698),(-8159090380113836,-5439393586742557),(0,2152720621883097)]⟩
def f34527 : AnnotatedLeaf := [⟨⟨44755441544527762,[11, 2, 12, 1, 6, 4]⟩,.terminal⟩,⟨⟨27302152493400173,[11, 0, 2, 1, 6, 10]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t34527 : CornerProof.Search := (.branch (1,1) (.branch (2,1) .done (.branch (2,3) .done (.branch (0,0) .done (.branch (0,1) .done (.branch (2,0) .done .done))))) .done)
def c35212 : Cut := ⟨35212,[(69563337894946331,70742377520284405),(344869090411386463,346637649849393573),(7074237752028440,8842797190035550),(15638256561884849,16318180760227669),(-8879972565267777,-8610882487532389),(12918559768513571,13258521867684981),(-9687242798473938,-9552697759606245),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]⟩
def f35212 : AnnotatedLeaf := [⟨⟨35409838210906449,[0, 2, 7, 10, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨36647755827021486,[0, 9, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t35212 : CornerProof.Search := (.branch (0,1) .done (.branch (0,0) .done (.branch (2,0) (.branch (2,3) .done (.branch (1,1) (.branch (1,0) .done .done) .done)) .done)))
def c35288 : Cut := ⟨35288,[(56593902016227524,58951981266903670),(367860363105478894,374934600857507334),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-2152720621883098,-1076360310941549),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(2152720621883097,4305441243766194)]⟩
def f35288 : AnnotatedLeaf := [⟨⟨5714146959023760,[4, 0, 2, 12, 1, 8]⟩,(.rotate 1 .terminal)⟩,⟨⟨66343447078904175,[4, 0, 6, 7, 12, 1, 8]⟩,(.rotate 1 .terminal)⟩]
def t35288 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) .done (.branch (2,0) (.branch (1,0) (.branch (0,0) .done (.branch (1,1) .done .done)) .done) .done)))
def c35297 : Cut := ⟨35297,[(61310060517579817,63668139768255964),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-13598483966856393,-10878787173485114),(-7534522176590841,-6458161865649292),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,1076360310941548)]⟩
def f35297 : AnnotatedLeaf := [⟨⟨18276275477938986,[0, 6, 2, 7, 1, 5, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨53781318559988949,[0, 6, 2, 7, 12, 1, 8, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t35297 : CornerProof.Search := (.branch (2,0) (.branch (2,3) .done (.branch (1,3) (.branch (1,1) (.branch (0,1) .done (.branch (2,1) .done .done)) .done) .done)) .done)
def c3246 : Cut := ⟨3246,[(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]⟩
def f3246 : AnnotatedLeaf := [⟨⟨24523628600832271,[0, 9, 2, 10, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12616428599766416,[0, 9, 8, 10, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨34917536837329247,[0, 8, 5, 1, 11, 4, 7]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩]
def t3246 : CornerProof.Search := (.branch (1,0) .done (.branch (2,0) (.branch (2,1) .done (.branch (1,1) .done (.branch (0,0) (.branch (0,1) .done .done) .done))) .done))
def c3722 : Cut := ⟨3722,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f3722 : AnnotatedLeaf := [⟨⟨26380020339247307,[2, 10, 1, 5, 0, 9, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨1350480511793460,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨44327093186887167,[0, 9, 6, 2, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩]
def t3722 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) .done (.branch (1,0) .done (.branch (0,3) .done (.branch (0,0) (.branch (2,0) .done .done) .done)))))
def cuts : List Cut := [c34336,c34481,c34527,c35212,c35288,c35297,c3246,c3722]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f34336,t34336,c34336.box),(f34481,t34481,c34481.box),(f34527,t34527,c34527.box),(f35212,t35212,c35212.box),(f35288,t35288,c35288.box),(f35297,t35297,c35297.box),(f3246,t3246,c3246.box),(f3722,t3722,c3722.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check34336 : FifthStrict.CornerKernel.rawCheck f34336 t34336 c34336.box = true := check_of_batch batchCheckOK 0 rfl
theorem area34336 : StrictCut c34336 := physical c34336 f34336 t34336 check34336
theorem check34481 : FifthStrict.CornerKernel.rawCheck f34481 t34481 c34481.box = true := check_of_batch batchCheckOK 1 rfl
theorem area34481 : StrictCut c34481 := physical c34481 f34481 t34481 check34481
theorem check34527 : FifthStrict.CornerKernel.rawCheck f34527 t34527 c34527.box = true := check_of_batch batchCheckOK 2 rfl
theorem area34527 : StrictCut c34527 := physical c34527 f34527 t34527 check34527
theorem check35212 : FifthStrict.CornerKernel.rawCheck f35212 t35212 c35212.box = true := check_of_batch batchCheckOK 3 rfl
theorem area35212 : StrictCut c35212 := physical c35212 f35212 t35212 check35212
theorem check35288 : FifthStrict.CornerKernel.rawCheck f35288 t35288 c35288.box = true := check_of_batch batchCheckOK 4 rfl
theorem area35288 : StrictCut c35288 := physical c35288 f35288 t35288 check35288
theorem check35297 : FifthStrict.CornerKernel.rawCheck f35297 t35297 c35297.box = true := check_of_batch batchCheckOK 5 rfl
theorem area35297 : StrictCut c35297 := physical c35297 f35297 t35297 check35297
theorem check3246 : FifthStrict.CornerKernel.rawCheck f3246 t3246 c3246.box = true := check_of_batch batchCheckOK 6 rfl
theorem area3246 : StrictCut c3246 := physical c3246 f3246 t3246 check3246
theorem check3722 : FifthStrict.CornerKernel.rawCheck f3722 t3722 c3722.box = true := check_of_batch batchCheckOK 7 rfl
theorem area3722 : StrictCut c3722 := physical c3722 f3722 t3722 check3722
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area34336
  · exact area34481
  · exact area34527
  · exact area35212
  · exact area35288
  · exact area35297
  · exact area3246
  · exact area3722
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0915
