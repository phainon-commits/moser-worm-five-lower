import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0766
def c11911 : Cut := ⟨11911,[(58362461454234633,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f11911 : AnnotatedLeaf := [⟨⟨8058581933992523,[0, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9811816625376869,[0, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15628035910360147,[2, 7, 1, 11, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨12898485958850573,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11079390194104136,[0, 6, 2, 1, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨14581283415243685,[2, 10, 1, 8, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩]
def t11911 : CornerProof.Search := (.branch (1,3) (.branch (2,3) .done (.branch (1,1) (.branch (2,1) .done .done) .done)) .done)
def c11912 : Cut := ⟨11912,[(58362461454234633,58951981266903670),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-2152720621883098,-1076360310941549),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f11912 : AnnotatedLeaf := [⟨⟨8535366921614174,[9, 6, 2, 7, 1, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨1605449752406091,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨21239888812395719,[0, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8671218112460196,[4, 0, 6, 2, 7, 1, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3685513837529617,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨28320156601522136,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t11912 : CornerProof.Search := (.branch (2,1) (.branch (0,1) .done (.branch (1,1) .done (.branch (2,3) .done .done))) .done)
def c11913 : Cut := ⟨11913,[(58362461454234633,58951981266903670),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-2152720621883098,-1076360310941549),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f11913 : AnnotatedLeaf := [⟨⟨6113522859329650,[4, 0, 6, 2, 10, 1, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨14970322855276332,[0, 6, 2, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5078541982052352,[2, 7, 10, 1, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1234658307021513,[2, 1, 8, 4, 12, 9]⟩,.terminal⟩,⟨⟨16655185768862150,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨28005362265385936,[0, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩]
def t11913 : CornerProof.Search := (.branch (2,1) (.branch (0,1) .done (.branch (0,0) .done (.branch (2,3) .done .done))) .done)
def c12461 : Cut := ⟨12461,[(0,4716158501352293),(123799160660497704,127336279536511924),(0,14148475504056880),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,6458161865649291)]⟩
def f12461 : AnnotatedLeaf := [⟨⟨3462450764158739,[7, 0, 8, 5, 10, 1, 11, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3370558885016307,[7, 0, 2, 3, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩,⟨⟨1409634753817497,[0, 2, 5, 10, 1, 6, 4, 7]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨14227668323968644,[0, 8, 3, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 3 true) .terminal (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩,⟨⟨27191785479491981,[7, 0, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨22395495831474766,[7, 0, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t12461 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done (.branch (2,3) .done (.branch (1,3) .done .done))) .done)
def c12550 : Cut := ⟨12550,[(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(0,14148475504056880),(-16318180760227671,-10878787173485114),(10225422953944710,10763603109415485),(-16318180760227671,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,0),(2152720621883097,6458161865649291)]⟩
def f12550 : AnnotatedLeaf := [⟨⟨374288616970309,[9, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19434608383177502,[0, 2, 5, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨20851404582395255,[0, 2, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨5406913991924844,[0, 8, 1, 11, 6, 4, 7, 12]⟩,(.cut 3 7 true (.side 6 true) .terminal .terminal)⟩,⟨⟨19983562302427405,[0, 8, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6006816161032618,[9, 5, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩]
def t12550 : CornerProof.Search := (.branch (2,0) (.branch (1,0) (.branch (2,3) .done .done) (.branch (1,3) .done .done)) .done)
def c12621 : Cut := ⟨12621,[(58951981266903670,61310060517579817),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-1359848396685640,-679924198342820),(-3767261088295421,-3229080932824647),(-4759469388399738,-4079545190056918),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]⟩
def f12621 : AnnotatedLeaf := [⟨⟨4766248332659644,[2, 10, 1, 11, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨4400206563586076,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨31580099585700444,[2, 7, 10, 1, 11, 8, 5, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨10689207174393432,[0, 9, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7986101209703823,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12635731171884514,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t12621 : CornerProof.Search := (.branch (1,3) .done (.branch (0,1) .done (.branch (2,0) (.branch (2,3) .done .done) .done)))
def c12864 : Cut := ⟨12864,[(70742377520284405,75458536021636699),(343100530973379353,344869090411386463),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-8610882487532389,-7534522176590841),(-13598483966856393,-10878787173485114),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f12864 : AnnotatedLeaf := [⟨⟨2289742750921978,[0, 6, 2, 1, 11, 3, 5, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6088098424225376,[2, 7, 1, 4, 0, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨2968581348246259,[9, 6, 2, 7, 1, 3, 5, 12]⟩,.terminal⟩,⟨⟨7778247196369589,[0, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨44037272155653839,[0, 6, 2, 7, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨8895652162510892,[0, 6, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩]
def t12864 : CornerProof.Search := (.branch (1,3) .done (.branch (2,1) (.branch (1,1) .done (.branch (1,0) .done .done)) .done))
def c12923 : Cut := ⟨12923,[(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(1768559438007110,3537118876014220),(-13598483966856393,-12238635570170754),(-7534522176590841,-6458161865649292),(-14958332363542032,-13598483966856393),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f12923 : AnnotatedLeaf := [⟨⟨8683753170777687,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨15942850246936604,[0, 6, 2, 7, 10, 1, 8, 4]⟩,.terminal⟩,⟨⟨23803201579696666,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨185136639427789,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2588406989754638,[0, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨20854245411334550,[0, 6, 2, 7, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t12923 : CornerProof.Search := (.branch (0,3) (.branch (1,1) (.branch (1,0) (.branch (0,0) .done .done) .done) .done) .done)
def cuts : List Cut := [c11911,c11912,c11913,c12461,c12550,c12621,c12864,c12923]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f11911,t11911,c11911.box),(f11912,t11912,c11912.box),(f11913,t11913,c11913.box),(f12461,t12461,c12461.box),(f12550,t12550,c12550.box),(f12621,t12621,c12621.box),(f12864,t12864,c12864.box),(f12923,t12923,c12923.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check11911 : FifthStrict.CornerKernel.rawCheck f11911 t11911 c11911.box = true := check_of_batch batchCheckOK 0 rfl
theorem area11911 : StrictCut c11911 := physical c11911 f11911 t11911 check11911
theorem check11912 : FifthStrict.CornerKernel.rawCheck f11912 t11912 c11912.box = true := check_of_batch batchCheckOK 1 rfl
theorem area11912 : StrictCut c11912 := physical c11912 f11912 t11912 check11912
theorem check11913 : FifthStrict.CornerKernel.rawCheck f11913 t11913 c11913.box = true := check_of_batch batchCheckOK 2 rfl
theorem area11913 : StrictCut c11913 := physical c11913 f11913 t11913 check11913
theorem check12461 : FifthStrict.CornerKernel.rawCheck f12461 t12461 c12461.box = true := check_of_batch batchCheckOK 3 rfl
theorem area12461 : StrictCut c12461 := physical c12461 f12461 t12461 check12461
theorem check12550 : FifthStrict.CornerKernel.rawCheck f12550 t12550 c12550.box = true := check_of_batch batchCheckOK 4 rfl
theorem area12550 : StrictCut c12550 := physical c12550 f12550 t12550 check12550
theorem check12621 : FifthStrict.CornerKernel.rawCheck f12621 t12621 c12621.box = true := check_of_batch batchCheckOK 5 rfl
theorem area12621 : StrictCut c12621 := physical c12621 f12621 t12621 check12621
theorem check12864 : FifthStrict.CornerKernel.rawCheck f12864 t12864 c12864.box = true := check_of_batch batchCheckOK 6 rfl
theorem area12864 : StrictCut c12864 := physical c12864 f12864 t12864 check12864
theorem check12923 : FifthStrict.CornerKernel.rawCheck f12923 t12923 c12923.box = true := check_of_batch batchCheckOK 7 rfl
theorem area12923 : StrictCut c12923 := physical c12923 f12923 t12923 check12923
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area11911
  · exact area11912
  · exact area11913
  · exact area12461
  · exact area12550
  · exact area12621
  · exact area12864
  · exact area12923
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0766
