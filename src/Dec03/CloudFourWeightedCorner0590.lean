import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0590
def c28047 : Cut := ⟨28047,[(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-6799241983428197),(-6458161865649292,-2152720621883098),(-2719696793371279,0),(-2152720621883098,-1076360310941549)]⟩
def f28047 : AnnotatedLeaf := [⟨⟨11588468714633329,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨12185698122265917,[0, 9, 6, 2, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨24665478561716472,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16267739995787816,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7350208643524400,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t28047 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) .done (.branch (1,1) .done .done)))
def c28090 : Cut := ⟨28090,[(60131020892241743,61310060517579817),(336026293221350912,337794852659358022),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-4305441243766195,-822029429904979),(-13598483966856393,-10878787173485114),(-4305441243766195,-3229080932824647),(-4079545190056918,0),(0,2152720621883097)]⟩
def f28090 : AnnotatedLeaf := [⟨⟨1642978212072173,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7036454970511505,[4, 0, 6, 2, 7, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1415546358832369,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨17259751576913751,[0, 6, 2, 1, 11, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨44702862919598137,[2, 7, 10, 1, 8, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t28090 : CornerProof.Search := (.branch (2,0) (.branch (0,1) .done (.branch (2,1) .done .done)) .done)
def c28112 : Cut := ⟨28112,[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(679924198342819,1359848396685639),(-3767261088295421,-3229080932824647),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]⟩
def f28112 : AnnotatedLeaf := [⟨⟨10175857201136999,[0, 9, 6, 2, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11779962719126314,[0, 9, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10495676473593434,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨22809671064559353,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16796426579511833,[0, 9, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t28112 : CornerProof.Search := (.branch (1,3) .done (.branch (1,1) .done (.branch (1,0) .done .done)))
def c28116 : Cut := ⟨28116,[(60131020892241743,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(2719696793371278,4079545190056917),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-1076360310941549,-538180155470775)]⟩
def f28116 : AnnotatedLeaf := [⟨⟨11297500654602302,[0, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9631353189524509,[0, 9, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨15070703175983323,[0, 6, 2, 10, 1, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨12847915769493165,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨23210121248324633,[0, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t28116 : CornerProof.Search := (.branch (2,1) (.branch (0,1) .done (.branch (1,3) .done .done)) .done)
def c28195 : Cut := ⟨28195,[(58951981266903670,61310060517579817),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-5919981710178518,-5381801554707744),(227395752385191,5439393586742556),(-9149062643003164,-8610882487532389),(0,5439393586742556),(-2152720621883098,0)]⟩
def f28195 : AnnotatedLeaf := [⟨⟨16630028644713630,[2, 10, 11, 5, 12, 0, 7]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨10403737674553546,[2, 7, 1, 5, 12, 0]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨19722017407715743,[0, 9, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14324212875576298,[2, 7, 10, 11, 5, 12, 0, 9]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩,⟨⟨10977597435368717,[2, 1, 4, 12, 0, 9, 7]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩]
def t28195 : CornerProof.Search := (.branch (0,1) .done (.branch (1,1) (.branch (1,0) .done .done) .done))
def c28220 : Cut := ⟨28220,[(64847179393594037,66026219018932111),(332489174345336692,339563412097365133),(0,14148475504056880),(0,679924198342819),(-3229080932824647,-2690900777353873),(-5439393586742557,0),(-4305441243766195,-2540662134936672),(0,2719696793371278),(-2152720621883098,0)]⟩
def f28220 : AnnotatedLeaf := [⟨⟨21971790837463474,[0, 6, 2, 10, 1, 3, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨1481052692593150,[0, 9, 2, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨5268259611148645,[0, 9, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨22654655363945410,[0, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨20681835532777255,[0, 2, 7, 1, 11, 8, 5]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def t28220 : CornerProof.Search := (.branch (2,0) (.branch (1,3) .done (.branch (1,0) .done .done)) .done)
def c28233 : Cut := ⟨28233,[(61310060517579817,62489100142917890),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(-5381801554707744,-4843621399236970),(0,339962099171409),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,0)]⟩
def f28233 : AnnotatedLeaf := [⟨⟨2894375789313449,[0, 2, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨23166578547948876,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18263527354895699,[0, 9, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨19380767092973709,[0, 9, 2, 7, 1, 11, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨8352345252796201,[0, 2, 10, 1, 11, 4, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t28233 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (0,0) .done .done)) .done)
def c28246 : Cut := ⟨28246,[(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-6996342021120067,-6458161865649292),(4759469388399736,5439393586742556),(-7534522176590841,-6996342021120067),(679924198342819,2719696793371278),(-3229080932824647,-1076360310941549)]⟩
def f28246 : AnnotatedLeaf := [⟨⟨3202669738142187,[0, 6, 2, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21725630949028467,[0, 9, 6, 2, 7, 1, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨6446468509850472,[0, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨26171555322288960,[0, 9, 6, 2, 10, 1, 11, 4, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨14511269518617847,[0, 9, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t28246 : CornerProof.Search := (.branch (0,3) .done (.branch (0,0) (.branch (2,3) .done .done) .done))
def cuts : List Cut := [c28047,c28090,c28112,c28116,c28195,c28220,c28233,c28246]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f28047,t28047,c28047.box),(f28090,t28090,c28090.box),(f28112,t28112,c28112.box),(f28116,t28116,c28116.box),(f28195,t28195,c28195.box),(f28220,t28220,c28220.box),(f28233,t28233,c28233.box),(f28246,t28246,c28246.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check28047 : FifthStrict.CornerKernel.rawCheck f28047 t28047 c28047.box = true := check_of_batch batchCheckOK 0 rfl
theorem area28047 : StrictCut c28047 := physical c28047 f28047 t28047 check28047
theorem check28090 : FifthStrict.CornerKernel.rawCheck f28090 t28090 c28090.box = true := check_of_batch batchCheckOK 1 rfl
theorem area28090 : StrictCut c28090 := physical c28090 f28090 t28090 check28090
theorem check28112 : FifthStrict.CornerKernel.rawCheck f28112 t28112 c28112.box = true := check_of_batch batchCheckOK 2 rfl
theorem area28112 : StrictCut c28112 := physical c28112 f28112 t28112 check28112
theorem check28116 : FifthStrict.CornerKernel.rawCheck f28116 t28116 c28116.box = true := check_of_batch batchCheckOK 3 rfl
theorem area28116 : StrictCut c28116 := physical c28116 f28116 t28116 check28116
theorem check28195 : FifthStrict.CornerKernel.rawCheck f28195 t28195 c28195.box = true := check_of_batch batchCheckOK 4 rfl
theorem area28195 : StrictCut c28195 := physical c28195 f28195 t28195 check28195
theorem check28220 : FifthStrict.CornerKernel.rawCheck f28220 t28220 c28220.box = true := check_of_batch batchCheckOK 5 rfl
theorem area28220 : StrictCut c28220 := physical c28220 f28220 t28220 check28220
theorem check28233 : FifthStrict.CornerKernel.rawCheck f28233 t28233 c28233.box = true := check_of_batch batchCheckOK 6 rfl
theorem area28233 : StrictCut c28233 := physical c28233 f28233 t28233 check28233
theorem check28246 : FifthStrict.CornerKernel.rawCheck f28246 t28246 c28246.box = true := check_of_batch batchCheckOK 7 rfl
theorem area28246 : StrictCut c28246 := physical c28246 f28246 t28246 check28246
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area28047
  · exact area28090
  · exact area28112
  · exact area28116
  · exact area28195
  · exact area28220
  · exact area28233
  · exact area28246
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0590
