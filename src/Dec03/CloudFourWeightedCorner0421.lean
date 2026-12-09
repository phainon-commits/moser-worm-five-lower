import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0421
def c21474 : Cut := ⟨21474,[(58362461454234633,58951981266903670),(328952055469322472,332489174345336692),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-2152720621883098,-1614540466412324),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f21474 : AnnotatedLeaf := [⟨⟨7898296725525598,[9, 2, 10, 1, 5, 12]⟩,.terminal⟩,⟨⟨8944846089237716,[9, 2, 7, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4089102873301311,[2, 1, 11, 5, 12, 0, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19287089391097468,[0, 6, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8182534102161292,[9, 2, 7, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨23655724856604549,[2, 7, 10, 1, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t21474 : CornerProof.Search := (.branch (1,3) .done (.branch (0,0) .done .done))
def c21479 : Cut := ⟨21479,[(58951981266903670,61310060517579817),(328952055469322472,339563412097365133),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f21479 : AnnotatedLeaf := [⟨⟨12630572208439369,[4, 0, 9, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9734437640265018,[5, 0, 9, 6, 2, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨22222861256485014,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 8 true) .terminal .terminal))⟩,⟨⟨1977925111705742,[0, 9, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4582617768819705,[4, 0, 9, 6, 2, 10, 1, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨20909180052213085,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t21479 : CornerProof.Search := (.branch (2,1) .done (.branch (1,1) .done .done))
def c21532 : Cut := ⟨21532,[(61310060517579817,62489100142917890),(332489174345336692,339563412097365133),(5305678314021330,7074237752028440),(-679924198342820,0),(-4305441243766195,-3229080932824647),(-5439393586742557,-1359848396685640),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-1614540466412324,-1076360310941549)]⟩
def f21532 : AnnotatedLeaf := [⟨⟨19046531401459058,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4241887530930539,[2, 7, 10, 1, 11, 5, 0, 9]⟩,(.rotate 6 .terminal)⟩,⟨⟨6584345816263530,[0, 9, 6, 2, 10, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨29436757289118140,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9675666899782598,[0, 9, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨3072405100374067,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t21532 : CornerProof.Search := (.branch (2,3) (.branch (1,3) .done .done) .done)
def c21535 : Cut := ⟨21535,[(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(5305678314021330,7074237752028440),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f21535 : AnnotatedLeaf := [⟨⟨5741517027312751,[0, 9, 2, 7, 1, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17468070441565371,[0, 9, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨5828324738792648,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨5115228736962476,[2, 10, 1, 11, 3, 5, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨6207177051049467,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨31697276042245220,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t21535 : CornerProof.Search := (.branch (2,3) (.branch (1,3) .done .done) .done)
def c21594 : Cut := ⟨21594,[(56593902016227524,66026219018932111),(333373454064340247,334257733783343802),(0,7074237752028440),(3399620991714097,3739583090885507),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]⟩
def f21594 : AnnotatedLeaf := [⟨⟨15510063546551123,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨12841986726546466,[0, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨19543540259064686,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨21227280873939622,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨1282713226972318,[0, 9, 2, 7, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨1652009404853719,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t21594 : CornerProof.Search := (.branch (2,0) (.branch (2,3) .done .done) .done)
def c21715 : Cut := ⟨21715,[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]⟩
def f21715 : AnnotatedLeaf := [⟨⟨29311440168507765,[0, 9, 2, 7, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨2389023125236940,[0, 9, 2, 7, 1, 11, 4, 5, 12]⟩,(.cut 3 8 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨6489650097495143,[0, 6, 2, 7, 10, 1, 11, 3, 4, 5, 12]⟩,(.cut 4 10 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨931536436428329,[0, 2, 10, 1, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4591574383643432,[0, 6, 2, 1, 4, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨28344369826616324,[0, 2, 10, 1, 11, 4, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t21715 : CornerProof.Search := (.branch (0,3) .done (.branch (2,0) .done .done))
def c21865 : Cut := ⟨21865,[(74279496396298625,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-11558711371827934,-11218749272656524),(-9149062643003164,-8610882487532389),(-13598483966856393,-10878787173485114),(-10763603109415486,-8666438892535630),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f21865 : AnnotatedLeaf := [⟨⟨332001545477268,[0, 6, 2, 1, 11, 12]⟩,(.rotate 2 .terminal)⟩,⟨⟨25968436323624344,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8567350909707007,[0, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨19482017720991425,[0, 9, 6, 2, 7, 1, 8, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1238525710151123,[0, 9, 6, 2, 1, 11, 3, 8, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨16469261827976766,[6, 2, 7, 10, 1, 8, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def t21865 : CornerProof.Search := (.branch (0,3) (.branch (2,3) .done .done) .done)
def c25445 : Cut := ⟨25445,[(71190887830720333,71232063598742005),(344604553604916212,344728080908981231),(3597886077638097,3886116453789807),(-13935491528299065,-13647261152147355),(-7534522176590841,-7334798065236749),(-14073110761309414,-13598483966856393),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f25445 : AnnotatedLeaf := [⟨⟨18622017758080941,[6, 2, 7, 1, 11, 8, 5, 12, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨2213505525909731,[6, 2, 7, 1, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11746951982376034,[6, 2, 7, 10, 1, 8, 5, 12, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨26766844769800533,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨8447183630664092,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨4261090371096601,[6, 2, 7, 10, 1, 11, 5, 12, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t25445 : CornerProof.Search := (.branch (1,0) (.branch (2,0) .done .done) .done)
def cuts : List Cut := [c21474,c21479,c21532,c21535,c21594,c21715,c21865,c25445]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f21474,t21474,c21474.box),(f21479,t21479,c21479.box),(f21532,t21532,c21532.box),(f21535,t21535,c21535.box),(f21594,t21594,c21594.box),(f21715,t21715,c21715.box),(f21865,t21865,c21865.box),(f25445,t25445,c25445.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check21474 : FifthStrict.CornerKernel.rawCheck f21474 t21474 c21474.box = true := check_of_batch batchCheckOK 0 rfl
theorem area21474 : StrictCut c21474 := physical c21474 f21474 t21474 check21474
theorem check21479 : FifthStrict.CornerKernel.rawCheck f21479 t21479 c21479.box = true := check_of_batch batchCheckOK 1 rfl
theorem area21479 : StrictCut c21479 := physical c21479 f21479 t21479 check21479
theorem check21532 : FifthStrict.CornerKernel.rawCheck f21532 t21532 c21532.box = true := check_of_batch batchCheckOK 2 rfl
theorem area21532 : StrictCut c21532 := physical c21532 f21532 t21532 check21532
theorem check21535 : FifthStrict.CornerKernel.rawCheck f21535 t21535 c21535.box = true := check_of_batch batchCheckOK 3 rfl
theorem area21535 : StrictCut c21535 := physical c21535 f21535 t21535 check21535
theorem check21594 : FifthStrict.CornerKernel.rawCheck f21594 t21594 c21594.box = true := check_of_batch batchCheckOK 4 rfl
theorem area21594 : StrictCut c21594 := physical c21594 f21594 t21594 check21594
theorem check21715 : FifthStrict.CornerKernel.rawCheck f21715 t21715 c21715.box = true := check_of_batch batchCheckOK 5 rfl
theorem area21715 : StrictCut c21715 := physical c21715 f21715 t21715 check21715
theorem check21865 : FifthStrict.CornerKernel.rawCheck f21865 t21865 c21865.box = true := check_of_batch batchCheckOK 6 rfl
theorem area21865 : StrictCut c21865 := physical c21865 f21865 t21865 check21865
theorem check25445 : FifthStrict.CornerKernel.rawCheck f25445 t25445 c25445.box = true := check_of_batch batchCheckOK 7 rfl
theorem area25445 : StrictCut c25445 := physical c25445 f25445 t25445 check25445
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area21474
  · exact area21479
  · exact area21532
  · exact area21535
  · exact area21594
  · exact area21715
  · exact area21865
  · exact area25445
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0421
