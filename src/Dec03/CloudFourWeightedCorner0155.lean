import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0155
def c12725 : Cut := ⟨12725,[(64847179393594037,66026219018932111),(339563412097365133,340447691816368688),(3537118876014220,7074237752028440),(-4419507289228328,-4079545190056918),(-5381801554707744,-4843621399236970),(-8159090380113836,-5439393586742557),(-6996342021120067,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f12725 : AnnotatedLeaf := [⟨⟨14746468718891637,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨36657246496074975,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨6657429785429159,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩,⟨⟨1976248833919389,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨12020200203612774,[0, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t12725 : CornerProof.Search := (.branch (1,1) .done .done)
def c12822 : Cut := ⟨12822,[(73100456770960552,75458536021636699),(349290489006404238,350174768725407793),(3537118876014220,14148475504056880),(-19037877553598949,-18357953355256130),(-9149062643003164,-8610882487532389),(-16318180760227671,-12238635570170754),(-11301783264886261,-10763603109415486),(-5439393586742557,0),(-4305441243766195,-2152720621883098)]⟩
def f12822 : AnnotatedLeaf := [⟨⟨20143323007396131,[4, 0, 9, 6, 2, 7, 10, 1, 11, 3]⟩,(.cut 0 5 true (.side 0 true) (.cut 3 5 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4400235666053596,[4, 0, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2292484967845972,[4, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13814098923506529,[4, 0, 9, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 2 7 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨31407451473125704,[4, 0, 9, 6, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 5 true (.side 0 true) (.cut 3 5 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩]
def t12822 : CornerProof.Search := (.branch (2,3) .done .done)
def c13162 : Cut := ⟨13162,[(0,2358079250676146),(118493482346476374,120262041784483484),(0,10611356628042660),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-16205896293742129,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,0),(326932509909482,6458161865649291)]⟩
def f13162 : AnnotatedLeaf := [⟨⟨3025048846499936,[7, 0, 2, 5, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨1653651310843477,[0, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 4 6 true (.side 4 true) .terminal (.cut 4 6 true (.side 1 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal)))⟩,⟨⟨30120220873000150,[0, 2, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨26910405546747861,[0, 5, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨10348267460836511,[9, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t13162 : CornerProof.Search := (.branch (1,0) .done .done)
def c13297 : Cut := ⟨13297,[(61310060517579817,63668139768255964),(207805733965835432,208690013684838987),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(5779355685913965,6119317785085375),(-8610882487532389,-7534522176590841),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]⟩
def f13297 : AnnotatedLeaf := [⟨⟨9209581366277421,[0, 9, 7, 8, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15075360489529480,[0, 9, 2, 10, 1, 3, 6, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨25348826186974316,[0, 9, 7, 8, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨8741457837515735,[2, 10, 1, 6, 12, 0]⟩,(.rotate 3 .terminal)⟩,⟨⟨13682368157630982,[0, 9, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t13297 : CornerProof.Search := (.branch (0,0) .done .done)
def c13357 : Cut := ⟨13357,[(60131020892241743,61310060517579817),(333373454064340247,336910572940354467),(3537118876014220,4421398595017775),(-4419507289228328,-4079545190056918),(-3229080932824647,-2690900777353873),(-8159090380113836,-5439393586742557),(-4305441243766195,-3229080932824647),(-2379734694199870,-2039772595028460),(-538180155470775,0)]⟩
def f13357 : AnnotatedLeaf := [⟨⟨11500544986725441,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨13636930512328110,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨12830221968067474,[2, 7, 1, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨16842959284071300,[0, 9, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨17246937286735610,[2, 7, 10, 1, 11, 8, 4, 12, 0, 9, 6]⟩,(.rotate 7 .terminal)⟩]
def t13357 : CornerProof.Search := (.branch (0,1) .done .done)
def c13387 : Cut := ⟨13387,[(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,11810776491891972),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]⟩
def f13387 : AnnotatedLeaf := [⟨⟨12294598356270170,[5, 0, 2, 1, 8]⟩,.terminal⟩,⟨⟨14729058120438125,[4, 0, 2, 7, 1, 11]⟩,(.rotate 1 .terminal)⟩,⟨⟨14134968837447204,[0, 2, 7, 10, 1, 5]⟩,.terminal⟩,⟨⟨18653258490744532,[5, 0, 9, 7, 1, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨12245710233027903,[4, 12, 2, 7, 1]⟩,.terminal⟩]
def t13387 : CornerProof.Search := (.branch (1,0) .done .done)
def c13404 : Cut := ⟨13404,[(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(0,2719696793371278),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1614540466412324,-1076360310941549)]⟩
def f13404 : AnnotatedLeaf := [⟨⟨6516539620206034,[0, 9, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1069079972997006,[2, 7, 1, 4, 12, 0, 9]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨33779703073772141,[0, 9, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5719944574644808,[0, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨24972326796307945,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t13404 : CornerProof.Search := (.branch (1,3) .done .done)
def c15289 : Cut := ⟨15289,[(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def f15289 : AnnotatedLeaf := [⟨⟨512942271389366,[0, 2, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨18968365826415974,[0, 9, 2, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6035786694535969,[0, 6, 2, 10, 3, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨17083741319816105,[0, 2, 7, 10, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨29456757925770520,[0, 9, 6, 2, 7, 10, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t15289 : CornerProof.Search := (.branch (0,0) .done .done)
def cuts : List Cut := [c12725,c12822,c13162,c13297,c13357,c13387,c13404,c15289]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f12725,t12725,c12725.box),(f12822,t12822,c12822.box),(f13162,t13162,c13162.box),(f13297,t13297,c13297.box),(f13357,t13357,c13357.box),(f13387,t13387,c13387.box),(f13404,t13404,c13404.box),(f15289,t15289,c15289.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check12725 : FifthStrict.CornerKernel.rawCheck f12725 t12725 c12725.box = true := check_of_batch batchCheckOK 0 rfl
theorem area12725 : StrictCut c12725 := physical c12725 f12725 t12725 check12725
theorem check12822 : FifthStrict.CornerKernel.rawCheck f12822 t12822 c12822.box = true := check_of_batch batchCheckOK 1 rfl
theorem area12822 : StrictCut c12822 := physical c12822 f12822 t12822 check12822
theorem check13162 : FifthStrict.CornerKernel.rawCheck f13162 t13162 c13162.box = true := check_of_batch batchCheckOK 2 rfl
theorem area13162 : StrictCut c13162 := physical c13162 f13162 t13162 check13162
theorem check13297 : FifthStrict.CornerKernel.rawCheck f13297 t13297 c13297.box = true := check_of_batch batchCheckOK 3 rfl
theorem area13297 : StrictCut c13297 := physical c13297 f13297 t13297 check13297
theorem check13357 : FifthStrict.CornerKernel.rawCheck f13357 t13357 c13357.box = true := check_of_batch batchCheckOK 4 rfl
theorem area13357 : StrictCut c13357 := physical c13357 f13357 t13357 check13357
theorem check13387 : FifthStrict.CornerKernel.rawCheck f13387 t13387 c13387.box = true := check_of_batch batchCheckOK 5 rfl
theorem area13387 : StrictCut c13387 := physical c13387 f13387 t13387 check13387
theorem check13404 : FifthStrict.CornerKernel.rawCheck f13404 t13404 c13404.box = true := check_of_batch batchCheckOK 6 rfl
theorem area13404 : StrictCut c13404 := physical c13404 f13404 t13404 check13404
theorem check15289 : FifthStrict.CornerKernel.rawCheck f15289 t15289 c15289.box = true := check_of_batch batchCheckOK 7 rfl
theorem area15289 : StrictCut c15289 := physical c15289 f15289 t15289 check15289
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area12725
  · exact area12822
  · exact area13162
  · exact area13297
  · exact area13357
  · exact area13387
  · exact area13404
  · exact area15289
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0155
