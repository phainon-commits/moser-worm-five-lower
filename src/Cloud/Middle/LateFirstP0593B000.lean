import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0593B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,66026219018932111),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-5381801554707744,-4305441243766195),(-679924198342820,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]
def ruleR00 : FullHigh.Rule := .corner [⟨⟨5798052804971008,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨51094418419282688,[0, 6, 7, 1, 5]⟩,.terminal⟩,⟨⟨10727117527529216,[0, 2, 1, 11, 5]⟩,.terminal⟩,⟨⟨4438005286145024,[0, 9, 2, 1, 5]⟩,.terminal⟩] (.branch (2,3) (.branch (0,1) .done (.branch (2,1) (.branch (1,0) .done (.branch (1,3) .done (.branch (0,2) (.branch (0,0) (.branch (1,1) .done (.branch (2,0) .done .done)) .done) .done))) .done)) .done)
def boxR01 : Box := [(56593902016227524,66026219018932111),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-5381801554707744,-4305441243766195),(-679924198342820,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]
def ruleR01 : FullHigh.Rule := .corner [⟨⟨5798052804971008,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨51094418419282688,[0, 6, 7, 1, 5]⟩,.terminal⟩,⟨⟨10727117527529216,[0, 2, 1, 11, 5]⟩,.terminal⟩,⟨⟨4438005286145024,[0, 9, 2, 1, 5]⟩,.terminal⟩] (.branch (2,3) .done .done)
def boxR02 : Box := [(58951981266903670,61310060517579817),(311266461089251372,313035020527258482),(3537118876014220,5305678314021330),(8159090380113834,8499052479285243),(-5197195042814155,-4305441243766195),(-339962099171410,0),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]
def ruleR02 : FullHigh.Rule := .corner [⟨⟨47250728646560256,[10, 1, 5, 0, 6, 2]⟩,.terminal⟩,⟨⟨24806865391367680,[0, 6, 2, 1, 4]⟩,.terminal⟩] .done
def boxR03 : Box := [(70742377520284405,75458536021636699),(337794852659358022,339563412097365133),(7074237752028440,10611356628042660),(2719696793371278,3399620991714097),(-6996342021120067,-6458161865649292),(-2039772595028460,-1359848396685640),(-8610882487532389,-7547594144725260),(0,2719696793371278),(-2152720621883098,-617995470082825)]
def ruleR03 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 3, 5]⟩,.terminal⟩] .done
def boxR04 : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(0,3537118876014220),(2719696793371278,4079545190056917),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(1359848396685639,2719696793371278),(-1076360310941549,0)]
def ruleR04 : FullHigh.Rule := .corner [⟨⟨10317944026720512,[12, 0, 6, 2, 10, 1, 8, 5]⟩,.terminal⟩,⟨⟨44437659666256640,[0, 2, 10, 1, 8, 5, 12]⟩,.terminal⟩,⟨⟨17301990344950784,[5, 12, 0, 6, 2, 10, 1]⟩,.terminal⟩] .done
def boxR05 : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(5305678314021330,7074237752028440),(4759469388399736,5439393586742556),(-6727251943384680,-6458161865649292),(-339962099171410,0),(-6996342021120067,-6727251943384680),(0,1359848396685639),(-2152720621883098,-1076360310941549)]
def boxR05L : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(5305678314021330,7074237752028440),(4759469388399736,5439393586742556),(-6727251943384680,-6592706904516986),(-339962099171410,0),(-6996342021120067,-6727251943384680),(0,1359848396685639),(-2152720621883098,-1076360310941549)]
def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 5]⟩,.terminal⟩] .done
def boxR05R : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(5305678314021330,7074237752028440),(4759469388399736,5439393586742556),(-6592706904516986,-6458161865649292),(-339962099171410,0),(-6996342021120067,-6727251943384680),(0,1359848396685639),(-2152720621883098,-1076360310941549)]
def boxR05RL : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(5305678314021330,7074237752028440),(4759469388399736,5099431487571146),(-6592706904516986,-6458161865649292),(-339962099171410,0),(-6996342021120067,-6727251943384680),(0,1359848396685639),(-2152720621883098,-1076360310941549)]
def boxR05RLL : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(5305678314021330,7074237752028440),(4759469388399736,5099431487571146),(-6592706904516986,-6458161865649292),(-339962099171410,-169981049585705),(-6996342021120067,-6727251943384680),(0,1359848396685639),(-2152720621883098,-1076360310941549)]
def ruleR05RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 5]⟩,.terminal⟩] .done
def boxR05RLR : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(5305678314021330,7074237752028440),(4759469388399736,5099431487571146),(-6592706904516986,-6458161865649292),(-169981049585705,0),(-6996342021120067,-6727251943384680),(0,1359848396685639),(-2152720621883098,-1076360310941549)]
def boxR05RLRL : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(5305678314021330,7074237752028440),(4759469388399736,5099431487571146),(-6592706904516986,-6458161865649292),(-169981049585705,0),(-6996342021120067,-6727251943384680),(0,679924198342819),(-2152720621883098,-1076360310941549)]
def ruleR05RLRL : FullHigh.Rule := .corner [⟨⟨22466309635022080,[0, 6, 2, 1, 11, 5]⟩,.terminal⟩,⟨⟨49591284402905856,[1, 5, 0, 9, 6, 2]⟩,.terminal⟩] (.branch (2,3) (.branch (1,1) (.branch (1,3) .done (.branch (0,3) .done .done)) .done) .done)
def boxR05RLRR : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(5305678314021330,7074237752028440),(4759469388399736,5099431487571146),(-6592706904516986,-6458161865649292),(-169981049585705,0),(-6996342021120067,-6727251943384680),(679924198342819,1359848396685639),(-2152720621883098,-1076360310941549)]
def ruleR05RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR05RR : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(5305678314021330,7074237752028440),(5099431487571146,5439393586742556),(-6592706904516986,-6458161865649292),(-339962099171410,0),(-6996342021120067,-6727251943384680),(0,1359848396685639),(-2152720621883098,-1076360310941549)]
def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 5]⟩,.terminal⟩] .done
def boxR06 : Box := [(61310060517579817,66026219018932111),(336910572940354467,337794852659358022),(0,3537118876014220),(0,679924198342819),(-6458161865649292,-4305441243766195),(-3399620991714099,-2719696793371279),(-6727251943384680,-6458161865649292),(0,1359848396685639),(-1076360310941549,0)]
def boxR06L : Box := [(61310060517579817,66026219018932111),(336910572940354467,337352712799856244),(0,3537118876014220),(0,679924198342819),(-6458161865649292,-4305441243766195),(-3399620991714099,-2719696793371279),(-6727251943384680,-6458161865649292),(0,1359848396685639),(-1076360310941549,0)]
def ruleR06L : FullHigh.Rule := .corner [⟨⟨43924759873915648,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨15999077361648384,[0, 6, 2, 7, 1, 3, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨12133756802363904,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done
def boxR06R : Box := [(61310060517579817,66026219018932111),(337352712799856244,337794852659358022),(0,3537118876014220),(0,679924198342819),(-6458161865649292,-4305441243766195),(-3399620991714099,-2719696793371279),(-6727251943384680,-6458161865649292),(0,1359848396685639),(-1076360310941549,0)]
def boxR06RL : Box := [(61310060517579817,66026219018932111),(337352712799856244,337794852659358022),(0,3537118876014220),(0,679924198342819),(-6458161865649292,-4305441243766195),(-3399620991714099,-2719696793371279),(-6727251943384680,-6592706904516986),(0,1359848396685639),(-1076360310941549,0)]
def ruleR06RL : FullHigh.Rule := .corner [⟨⟨43924759873915648,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨15999077361648384,[0, 6, 2, 7, 1, 3, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨12133756802363904,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done
def boxR06RR : Box := [(61310060517579817,66026219018932111),(337352712799856244,337794852659358022),(0,3537118876014220),(0,679924198342819),(-6458161865649292,-4305441243766195),(-3399620991714099,-2719696793371279),(-6592706904516986,-6458161865649292),(0,1359848396685639),(-1076360310941549,0)]
def boxR06RRL : Box := [(61310060517579817,63668139768255964),(337352712799856244,337794852659358022),(0,3537118876014220),(0,679924198342819),(-6458161865649292,-4305441243766195),(-3399620991714099,-2719696793371279),(-6592706904516986,-6458161865649292),(0,1359848396685639),(-1076360310941549,0)]
def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨48339571904716032,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨23718022133211904,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done
def boxR06RRR : Box := [(63668139768255964,66026219018932111),(337352712799856244,337794852659358022),(0,3537118876014220),(0,679924198342819),(-6458161865649292,-4305441243766195),(-3399620991714099,-2719696793371279),(-6592706904516986,-6458161865649292),(0,1359848396685639),(-1076360310941549,0)]
def ruleR06RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 5, 12]⟩,.terminal⟩] .done
def boxR07 : Box := [(63668139768255964,66026219018932111),(325414936593308252,328952055469322472),(3537118876014220,7074237752028440),(2039772595028458,2379734694199868),(-6197169980619857,-4305441243766195),(-2889677842956984,-2719696793371279),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]
def ruleR07 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done
def boxR08 : Box := [(63668139768255964,66026219018932111),(325414936593308252,328952055469322472),(7074237752028440,14148475504056880),(2039772595028458,2719696793371278),(-6154049995771621,-4305441243766195),(-3399620991714099,-2719696793371279),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]
def ruleR08 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done
def boxR09 : Box := [(64847179393594037,66026219018932111),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]
def boxR09L : Box := [(64847179393594037,66026219018932111),(336026293221350912,336910572940354467),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]
def ruleR09L : FullHigh.Rule := .corner [⟨⟨44462827787984128,[7, 1, 3, 5, 0, 6, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨5194985987970816,[0, 2, 7, 1, 3, 5]⟩,.terminal⟩,⟨⟨22399780261972992,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done
def boxR09R : Box := [(64847179393594037,66026219018932111),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]
def boxR09RL : Box := [(64847179393594037,65436699206263074),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]
def boxR09RLL : Box := [(64847179393594037,65436699206263074),(336910572940354467,337352712799856244),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]
def ruleR09RLL : FullHigh.Rule := .corner [⟨⟨44462827787984128,[7, 1, 3, 5, 0, 6, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨5194985987970816,[0, 2, 7, 1, 3, 5]⟩,.terminal⟩,⟨⟨22399780261972992,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done
def boxR09RLR : Box := [(64847179393594037,65436699206263074),(337352712799856244,337794852659358022),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]
def boxR09RLRL : Box := [(64847179393594037,65436699206263074),(337352712799856244,337794852659358022),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]
def ruleR09RLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.rotate 7 .terminal)⟩] .done
def boxR09RLRR : Box := [(64847179393594037,65436699206263074),(337352712799856244,337794852659358022),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]
def ruleR09RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done
def boxR09RR : Box := [(65436699206263074,66026219018932111),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]
def ruleR09RR : FullHigh.Rule := .corner [⟨⟨44462827787984128,[7, 1, 3, 5, 0, 6, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨5194985987970816,[0, 2, 7, 1, 3, 5]⟩,.terminal⟩,⟨⟨22399780261972992,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done
def boxR10 : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(3537118876014220,5305678314021330),(2379734694199868,2719696793371278),(-5919981710178518,-5381801554707744),(-2039772595028460,-1359848396685640),(-7534522176590841,-6996342021120067),(0,1359848396685639),(-1076360310941549,0)]
def ruleR10 : FullHigh.Rule := .corner [⟨⟨13324727327664640,[0, 6, 2, 7, 1, 11, 4, 12]⟩,.terminal⟩,⟨⟨58732866710263296,[6, 2, 7, 1, 3, 4, 5, 0]⟩,.terminal⟩] .done
def boxR11 : Box := [(66026219018932111,68384298269608258),(337794852659358022,338679132378361577),(7074237752028440,10611356628042660),(2039772595028458,2719696793371278),(-6458161865649292,-5919981710178518),(-2719696793371279,-1359848396685640),(-6996342021120067,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,-1105275582277088)]
def ruleR11 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 5]⟩,.terminal⟩] .done
def boxR12 : Box := [(66615738831601147,67205258644270184),(338679132378361577,339563412097365133),(3537118876014220,5305678314021330),(2039772595028458,2719696793371278),(-6458161865649292,-5919981710178518),(-339962099171410,0),(-6996342021120067,-6861796982252374),(0,679924198342819),(-3229080932824647,-2152720621883098)]
def boxR12L : Box := [(66615738831601147,67205258644270184),(338679132378361577,339563412097365133),(3537118876014220,5305678314021330),(2039772595028458,2719696793371278),(-6458161865649292,-6189071787913905),(-339962099171410,0),(-6996342021120067,-6861796982252374),(0,679924198342819),(-3229080932824647,-2152720621883098)]
def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR12R : Box := [(66615738831601147,67205258644270184),(338679132378361577,339563412097365133),(3537118876014220,5305678314021330),(2039772595028458,2719696793371278),(-6189071787913905,-5919981710178518),(-339962099171410,0),(-6996342021120067,-6861796982252374),(0,679924198342819),(-3229080932824647,-2152720621883098)]
def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done
def boxR13 : Box := [(66026219018932111,66615738831601147),(338679132378361577,339563412097365133),(3537118876014220,5305678314021330),(2039772595028458,2719696793371278),(-6458161865649292,-5919981710178518),(-339962099171410,0),(-6996342021120067,-6861796982252374),(0,679924198342819),(-3229080932824647,-2152720621883098)]
def boxR13L : Box := [(66026219018932111,66615738831601147),(338679132378361577,339563412097365133),(3537118876014220,5305678314021330),(2039772595028458,2719696793371278),(-6458161865649292,-6189071787913905),(-339962099171410,0),(-6996342021120067,-6861796982252374),(0,679924198342819),(-3229080932824647,-2152720621883098)]
def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR13R : Box := [(66026219018932111,66615738831601147),(338679132378361577,339563412097365133),(3537118876014220,5305678314021330),(2039772595028458,2719696793371278),(-6189071787913905,-5919981710178518),(-339962099171410,0),(-6996342021120067,-6861796982252374),(0,679924198342819),(-3229080932824647,-2152720621883098)]
def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done
def boxR14 : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(5305678314021330,7074237752028440),(2039772595028458,2719696793371278),(-6458161865649292,-5919981710178518),(-339962099171410,0),(-6996342021120067,-6458161865649292),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]
def boxR14L : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(5305678314021330,7074237752028440),(2039772595028458,2719696793371278),(-6458161865649292,-5919981710178518),(-339962099171410,0),(-6996342021120067,-6727251943384680),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]
def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done
def boxR14R : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(5305678314021330,7074237752028440),(2039772595028458,2719696793371278),(-6458161865649292,-5919981710178518),(-339962099171410,0),(-6727251943384680,-6458161865649292),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]
def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 5]⟩,(.rotate 3 .terminal)⟩] .done
def boxR15 : Box := [(67205258644270184,68384298269608258),(338679132378361577,339563412097365133),(7074237752028440,10611356628042660),(2039772595028458,2719696793371278),(-6458161865649292,-5919981710178518),(-2719696793371279,-1359848396685640),(-6996342021120067,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,-1163969374924742)]
def ruleR15 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 5]⟩,.terminal⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00,boxR00),(ruleR01,boxR01),(ruleR02,boxR02),(ruleR03,boxR03),(ruleR04,boxR04),(ruleR05L,boxR05L),(ruleR05RLL,boxR05RLL),(ruleR05RLRL,boxR05RLRL),(ruleR05RLRR,boxR05RLRR),(ruleR05RR,boxR05RR),(ruleR06L,boxR06L),(ruleR06RL,boxR06RL),(ruleR06RRL,boxR06RRL),(ruleR06RRR,boxR06RRR),(ruleR07,boxR07),(ruleR08,boxR08),(ruleR09L,boxR09L),(ruleR09RLL,boxR09RLL),(ruleR09RLRL,boxR09RLRL),(ruleR09RLRR,boxR09RLRR),(ruleR09RR,boxR09RR),(ruleR10,boxR10),(ruleR11,boxR11),(ruleR12L,boxR12L),(ruleR12R,boxR12R),(ruleR13L,boxR13L),(ruleR13R,boxR13R),(ruleR14L,boxR14L),(ruleR14R,boxR14R),(ruleR15,boxR15)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((593,93,8,0),boxR00),((593,93,9,0),boxR01),((593,137,1,0),boxR02),((593,298,6,0),boxR03),((593,354,7,0),boxR04),((593,392,0,0),boxR05),((593,503,0,0),boxR06),((593,556,0,0),boxR07),((593,556,2,0),boxR08),((593,600,4,0),boxR09),((593,721,1,0),boxR10),((593,727,5,0),boxR11),((593,734,0,0),boxR12),((593,734,1,0),boxR13),((593,734,3,0),boxR14),((593,736,4,0),boxR15)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 593 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 593 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit
theorem source_R00 : stationaryView.lookup (593,93,8,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit
theorem source_R01 : stationaryView.lookup (593,93,9,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit
theorem source_R02 : stationaryView.lookup (593,137,1,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 2 rfl
theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit
theorem source_R03 : stationaryView.lookup (593,298,6,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 3 rfl
theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit
theorem source_R04 : stationaryView.lookup (593,354,7,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 4 rfl
theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit
theorem geometryR05RLL : EfficientHigh.check ruleR05RLL boxR05RLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLL boxR05RLL).symm.trans geometryR05RLL) hit
theorem geometryR05RLRL : EfficientHigh.check ruleR05RLRL boxR05RLRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR05RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLRL boxR05RLRL).symm.trans geometryR05RLRL) hit
theorem geometryR05RLRR : EfficientHigh.check ruleR05RLRR boxR05RLRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR05RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLRR boxR05RLRR).symm.trans geometryR05RLRR) hit
theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RLR 7 hit with left | right
  · exact areaR05RLRL p w left
  · exact areaR05RLRR p w right
theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 5 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right
theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit
theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 3 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right
theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05 4 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right
theorem source_R05 : stationaryView.lookup (593,392,0,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 5 rfl
theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit
theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit
theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit
theorem geometryR06RRR : EfficientHigh.check ruleR06RRR boxR06RRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRR boxR06RRR).symm.trans geometryR06RRR) hit
theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 0 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right
theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 6 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right
theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06 1 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right
theorem source_R06 : stationaryView.lookup (593,503,0,0) = some boxR06 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 6 rfl
theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit
theorem source_R07 : stationaryView.lookup (593,556,0,0) = some boxR07 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 7 rfl
theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit
theorem source_R08 : stationaryView.lookup (593,556,2,0) = some boxR08 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 8 rfl
theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := CloudMiddle.rule_of_checkRules batchRulesOK 16 rfl
theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit
theorem geometryR09RLL : EfficientHigh.check ruleR09RLL boxR09RLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 17 rfl
theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLL boxR09RLL).symm.trans geometryR09RLL) hit
theorem geometryR09RLRL : EfficientHigh.check ruleR09RLRL boxR09RLRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 18 rfl
theorem areaR09RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLRL boxR09RLRL).symm.trans geometryR09RLRL) hit
theorem geometryR09RLRR : EfficientHigh.check ruleR09RLRR boxR09RLRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 19 rfl
theorem areaR09RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLRR boxR09RLRR).symm.trans geometryR09RLRR) hit
theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RLR 3 hit with left | right
  · exact areaR09RLRL p w left
  · exact areaR09RLRR p w right
theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 1 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right
theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 20 rfl
theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit
theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 0 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right
theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09 1 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right
theorem source_R09 : stationaryView.lookup (593,600,4,0) = some boxR09 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 9 rfl
theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := CloudMiddle.rule_of_checkRules batchRulesOK 21 rfl
theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit
theorem source_R10 : stationaryView.lookup (593,721,1,0) = some boxR10 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 10 rfl
theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := CloudMiddle.rule_of_checkRules batchRulesOK 22 rfl
theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit
theorem source_R11 : stationaryView.lookup (593,727,5,0) = some boxR11 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 11 rfl
theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := CloudMiddle.rule_of_checkRules batchRulesOK 23 rfl
theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit
theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := CloudMiddle.rule_of_checkRules batchRulesOK 24 rfl
theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit
theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12 4 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right
theorem source_R12 : stationaryView.lookup (593,734,0,0) = some boxR12 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 12 rfl
theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := CloudMiddle.rule_of_checkRules batchRulesOK 25 rfl
theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit
theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := CloudMiddle.rule_of_checkRules batchRulesOK 26 rfl
theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit
theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13 4 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right
theorem source_R13 : stationaryView.lookup (593,734,1,0) = some boxR13 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 13 rfl
theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := CloudMiddle.rule_of_checkRules batchRulesOK 27 rfl
theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit
theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := CloudMiddle.rule_of_checkRules batchRulesOK 28 rfl
theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit
theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14 6 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right
theorem source_R14 : stationaryView.lookup (593,734,3,0) = some boxR14 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 14 rfl
theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := CloudMiddle.rule_of_checkRules batchRulesOK 29 rfl
theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit
theorem source_R15 : stationaryView.lookup (593,736,4,0) = some boxR15 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 15 rfl
end FifthStrict.CloudMiddle.LateFirstP0593B000
