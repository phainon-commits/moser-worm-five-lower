import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0710
def c19982 : Cut := ⟨19982,[(56593902016227524,61310060517579817),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,14958332363542030),(-5381801554707744,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def f19982 : AnnotatedLeaf := [⟨⟨18364036223157629,[0, 9, 2, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7511603466173542,[0, 9, 2, 10, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9318460390868730,[0, 9, 5, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨36863493957728033,[0, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t19982 : CornerProof.Search := (.branch (0,1) (.branch (1,1) (.branch (2,1) (.branch (2,3) .done .done) .done) .done) .done)
def c20170 : Cut := ⟨20170,[(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(7534522176590839,8610882487532388),(0,1359848396685639),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f20170 : AnnotatedLeaf := [⟨⟨10780346689416167,[0, 9, 2, 8, 3, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨2401101200575694,[0, 9, 2, 3, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 3 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨34499888393712143,[0, 9, 8, 5, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨24376257754223930,[0, 9, 2, 8, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 8 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t20170 : CornerProof.Search := (.branch (2,3) (.branch (1,1) .done (.branch (2,0) .done (.branch (2,1) .done .done))) .done)
def c20178 : Cut := ⟨20178,[(0,4716158501352293),(116724922908469264,120262041784483484),(7074237752028440,10611356628042660),(0,1359848396685639),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f20178 : AnnotatedLeaf := [⟨⟨44041671992350195,[0, 9, 2, 5, 1, 11, 4, 7, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨436123400203911,[5, 1, 11, 4, 7, 12, 0]⟩,.terminal⟩,⟨⟨5022232219925675,[0, 2, 3, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨22557566425448153,[0, 9, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t20178 : CornerProof.Search := (.branch (2,3) (.branch (1,3) .done (.branch (1,0) .done (.branch (0,0) .done .done))) .done)
def c20203 : Cut := ⟨20203,[(1179039625338073,2358079250676146),(122914880941494149,123799160660497704),(5305678314021330,14148475504056880),(-679924198342820,0),(8610882487532388,9687242798473936),(2719696793371278,3399620991714097),(10225422953944710,10763603109415485),(-2719696793371279,0),(1076360310941548,3229080932824645)]⟩
def f20203 : AnnotatedLeaf := [⟨⟨19667404164615477,[0, 9, 2, 1, 11, 6, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨18681496815706924,[0, 9, 2, 8, 5, 10, 1, 6, 4, 12]⟩,(.cut 2 7 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨16268525639734825,[0, 9, 8, 5, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨17440167417870708,[0, 9, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t20203 : CornerProof.Search := (.branch (0,3) (.branch (1,0) (.branch (0,0) .done (.branch (2,3) .done .done)) .done) .done)
def c20224 : Cut := ⟨20224,[(4716158501352293,7074237752028440),(127336279536511924,130873398412526144),(0,14148475504056880),(0,1359848396685639),(6458161865649291,8610882487532388),(-5439393586742557,-4079545190056918),(8610882487532388,10763603109415485),(-5439393586742557,0),(0,6458161865649291)]⟩
def f20224 : AnnotatedLeaf := [⟨⟨11497146390302642,[0, 8, 2, 5, 1, 4, 7]⟩,(.rotate 6 .terminal)⟩,⟨⟨13520529251379993,[0, 8, 3, 1, 4, 7]⟩,(.rotate 4 .terminal)⟩,⟨⟨43949790373402039,[0, 8, 2, 1, 4, 7]⟩,(.rotate 5 .terminal)⟩,⟨⟨3090128022843260,[0, 2, 3, 1, 4, 7]⟩,(.rotate 4 .terminal)⟩]
def t20224 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (1,1) (.branch (1,3) .done .done) .done) .done))
def c20260 : Cut := ⟨20260,[(61310060517579817,62489100142917890),(206921454246831877,208690013684838987),(4421398595017775,5305678314021330),(14958332363542030,15638256561884849),(-7534522176590841,-6458161865649292),(6119317785085375,6799241983428195),(-9687242798473938,-8610882487532389),(2719696793371278,3059658892542687),(-1883630544147711,-1614540466412324)]⟩
def f20260 : AnnotatedLeaf := [⟨⟨4154550984526110,[0, 2, 10, 1, 11, 6, 12]⟩,.terminal⟩,⟨⟨61029207156711958,[0, 7, 8, 10, 1, 3, 11, 6, 12]⟩,(.cut 2 7 true (.side 10 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨4190187067657567,[8, 10, 1, 11, 6, 12, 0]⟩,(.rotate 6 .terminal)⟩,⟨⟨2683648829032300,[0, 9, 8, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t20260 : CornerProof.Search := (.branch (1,1) .done (.branch (2,1) (.branch (1,0) .done (.branch (2,0) .done .done)) .done))
def c20320 : Cut := ⟨20320,[(9432317002704587,18864634005409174),(141484755040568805,162707468296654125),(0,14148475504056880),(5439393586742556,8159090380113834),(2152720621883097,3229080932824645),(0,5439393586742556),(0,8610882487532388),(0,5439393586742556),(0,4305441243766194)]⟩
def f20320 : AnnotatedLeaf := [⟨⟨16653853008256677,[0, 2, 3, 11, 4]⟩,.terminal⟩,⟨⟨9572558823679491,[0, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨258884705065868,[0, 2, 3, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨45572297500925898,[0, 2, 3, 1, 4]⟩,.terminal⟩]
def t20320 : CornerProof.Search := (.branch (2,0) (.branch (0,1) .done (.branch (0,0) (.branch (0,3) .done .done) .done)) .done)
def c20488 : Cut := ⟨20488,[(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(0,7074237752028440),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2039772595028460,-1359848396685640),(-6458161865649292,-5381801554707744),(0,4079545190056917),(-3229080932824647,0)]⟩
def f20488 : AnnotatedLeaf := [⟨⟨7468318966369798,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20085260315358447,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨8930194033251037,[0, 9, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨35573820722948651,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t20488 : CornerProof.Search := (.branch (2,0) (.branch (0,3) .done (.branch (2,1) (.branch (0,0) .done .done) .done)) .done)
def cuts : List Cut := [c19982,c20170,c20178,c20203,c20224,c20260,c20320,c20488]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f19982,t19982,c19982.box),(f20170,t20170,c20170.box),(f20178,t20178,c20178.box),(f20203,t20203,c20203.box),(f20224,t20224,c20224.box),(f20260,t20260,c20260.box),(f20320,t20320,c20320.box),(f20488,t20488,c20488.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check19982 : FifthStrict.CornerKernel.rawCheck f19982 t19982 c19982.box = true := check_of_batch batchCheckOK 0 rfl
theorem area19982 : StrictCut c19982 := physical c19982 f19982 t19982 check19982
theorem check20170 : FifthStrict.CornerKernel.rawCheck f20170 t20170 c20170.box = true := check_of_batch batchCheckOK 1 rfl
theorem area20170 : StrictCut c20170 := physical c20170 f20170 t20170 check20170
theorem check20178 : FifthStrict.CornerKernel.rawCheck f20178 t20178 c20178.box = true := check_of_batch batchCheckOK 2 rfl
theorem area20178 : StrictCut c20178 := physical c20178 f20178 t20178 check20178
theorem check20203 : FifthStrict.CornerKernel.rawCheck f20203 t20203 c20203.box = true := check_of_batch batchCheckOK 3 rfl
theorem area20203 : StrictCut c20203 := physical c20203 f20203 t20203 check20203
theorem check20224 : FifthStrict.CornerKernel.rawCheck f20224 t20224 c20224.box = true := check_of_batch batchCheckOK 4 rfl
theorem area20224 : StrictCut c20224 := physical c20224 f20224 t20224 check20224
theorem check20260 : FifthStrict.CornerKernel.rawCheck f20260 t20260 c20260.box = true := check_of_batch batchCheckOK 5 rfl
theorem area20260 : StrictCut c20260 := physical c20260 f20260 t20260 check20260
theorem check20320 : FifthStrict.CornerKernel.rawCheck f20320 t20320 c20320.box = true := check_of_batch batchCheckOK 6 rfl
theorem area20320 : StrictCut c20320 := physical c20320 f20320 t20320 check20320
theorem check20488 : FifthStrict.CornerKernel.rawCheck f20488 t20488 c20488.box = true := check_of_batch batchCheckOK 7 rfl
theorem area20488 : StrictCut c20488 := physical c20488 f20488 t20488 check20488
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area19982
  · exact area20170
  · exact area20178
  · exact area20203
  · exact area20224
  · exact area20260
  · exact area20320
  · exact area20488
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0710
